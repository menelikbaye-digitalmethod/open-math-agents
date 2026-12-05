import OMAStatements.S_erdos_260
import Mathlib
noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos260
def au (x:ℝ):ℝ:=
 -x*Real.logb 2 x-(1-x)*Real.logb 2 (1-x)
def lx (S:Set ℕ) (n:ℕ):ℕ:=by
 classical
 exact if n∈S then 1 else 0
def aX (S:Set ℕ) (n:ℕ):ℝ:=
 by
  classical
  exact if n∈S then (n:ℝ)/(2:ℝ)^n else 0
def oc (S:Set ℕ):ℝ:=
 ∑' n:ℕ,aX S n
def d2 (S:Set ℕ):Set ℕ:=
 {n | n∈S/\0< n}
@[simp]
theorem iS (S:Set ℕ) (n:ℕ):
  aX (d2 S) n=aX S n:=by
 by_cases hn:n=0
 ·subst n
  simp [aX,d2]
 ·have hnpos:0< n:=Nat.pos_of_ne_zero hn
  by_cases hmem:n∈S
  ·simp [aX,d2,hnpos,hmem]
  ·simp [aX,d2,hmem]
theorem lJ {S:Set ℕ} (hS:S.Infinite):
  (d2 S).Infinite:=by
 have heq:d2 S=S \ ({0}:Set ℕ):=by
  ext n
  simp [d2,Nat.pos_iff_ne_zero]
 have hdiff:(S \ ({0}:Set ℕ)).Infinite:=
  hS.sdiff (Set.finite_singleton 0)
 simpa [heq] using hdiff
def ox (S:Set ℕ) (X:ℕ):ℕ:=
 by
  classical
  exact ((Finset.Icc 1 X).filter fun n=> n∈S).card
def cs (S:Set ℕ) (X:ℕ):ℕ:=
 by
  classical
  exact ((Finset.Ioc X (2*X)).filter fun n=> n∈S).card
@[simp]
theorem jD (S:Set ℕ) (X:ℕ):
  cs (d2 S) X=cs S X:=by
 classical
 unfold cs
 apply congrArg (fun s:Finset ℕ=> s.card)
 apply Finset.filter_congr
 intro n hn
 simp only [d2,Set.mem_ofPred_eq]
 constructor
 ·exact And.left
 ·intro hS
  exact ⟨hS,lt_of_le_of_lt (Nat.zero_le X) (Finset.mem_Ioc.mp hn).1⟩
def a4 (L:ℕ):ℕ:=2^L
structure bB (S:Set ℕ) where
 a:ℕ->ℕ
 b8:StrictMono a
 positive:∀ n,0< a n
 lX:Set.range a=S
def kv (S:Set ℕ) (hInfinite:S.Infinite)
  (hPositive:∀ n∈S,0< n):bB S where
 a:=Nat.nth fun n=> n∈S
 b8:=by
  apply Nat.nth_strictMono
  simpa only [Set.ofPred_mem_eq] using hInfinite
 positive:=by
  intro k
  apply hPositive _
  apply Nat.nth_mem_of_infinite
  simpa only [Set.ofPred_mem_eq] using hInfinite
 lX:=by
  apply Nat.range_nth_of_infinite
  simpa only [Set.ofPred_mem_eq] using hInfinite
def a8 {S:Set ℕ} (e:bB S) (k:ℕ):ℕ:=
 e.a (k+1)-e.a k
abbrev al:=List ℕ
namespace al
def cb (w:al):Prop:=∀ g∈w,0< g
def span (w:al):ℕ:=w.sum
def dX (w:al) (r:ℕ):ℕ:=(w.take r).sum
def bQ:al->ℕ->al
 | [],_=> []
 | g::gs,bound=>
   if bound< g then [g]
   else g::bQ gs (bound-g)
theorem bX (w:al) (bound:ℕ):
  (w.bQ bound).IsPrefix w:=by
 induction w generalizing bound with
 | nil=> simp [bQ]
 | cons g gs ih=>
   simp only [bQ]
   split_ifs with h
   ·simp
   ·rcases ih (bound-g) with ⟨tail,c9⟩
    exact ⟨tail,by simpa using congrArg (List.cons g) c9⟩
theorem it (w:al) (bound:ℕ):
  (w.bQ bound).length<=w.length:=
 (bX w bound).length_le
theorem iI (w:al) (bound:ℕ)
  (hpositive:w.cb):(w.bQ bound).cb:=by
 intro g hg
 exact hpositive g ((bX w bound).mem hg)
theorem ez (w:al) (bound:ℕ)
  (hcross:bound< w.span):bound< (w.bQ bound).span:=by
 induction w generalizing bound with
 | nil=> simp [al.span] at hcross
 | cons g gs ih=>
   simp only [bQ]
   by_cases hbg:bound< g
   ·simp [hbg,al.span]
   ·rw [if_neg hbg]
    simp only [al.span,List.sum_cons]
    have hgle:g<=bound:=Nat.le_of_not_gt hbg
    have c9:bound-g< al.span gs:=by
     simp only [al.span,List.sum_cons] at hcross
     simp only [al.span]
     omega
    have hrec:bound-g<
      (bQ gs (bound-g)).sum:=by
     simpa only [al.span] using ih (bound-g) c9
    omega
theorem eD (w:al) (bound cap:ℕ)
  (hcap:∀ g∈w,g<=cap):
  (w.bQ bound).span<=bound+cap:=by
 induction w generalizing bound with
 | nil=> simp [bQ,al.span]
 | cons g gs ih=>
   have hgcap:g<=cap:=hcap g (by simp)
   have htailcap:∀ x∈gs,x<=cap:=by
    intro x hx
    exact hcap x (by simp [hx])
   simp only [bQ]
   by_cases hbg:bound< g
   ·simp [hbg,al.span]
    omega
   ·rw [if_neg hbg]
    simp only [al.span,List.sum_cons]
    have hrec:(bQ gs (bound-g)).sum<=
      (bound-g)+cap:=by
     simpa only [al.span] using ih (bound-g) htailcap
    omega
theorem kg (w:al) (bound:ℕ):
  (w.bQ bound).span<=w.span:=by
 let p:=w.bQ bound
 have hp:p.IsPrefix w:=bX w bound
 obtain ⟨tail,c9⟩:=hp
 have hsum:w.span=p.span+tail.sum:=by
  rw [←c9]
  simp [al.span]
 change p.span<=w.span
 omega
def bA:al->ℕ->al
 | [],_=> []
 | g::gs,bound=>
   if bound<=g then [g]
   else g::bA gs (bound-g)
theorem fL (w:al) (bound:ℕ):
  (w.bA bound).IsPrefix w:=by
 induction w generalizing bound with
 | nil=> simp [bA]
 | cons g gs ih=>
   simp only [bA]
   by_cases hbg:bound<=g
   ·simp [hbg]
   ·rw [if_neg hbg]
    rcases ih (bound-g) with ⟨tail,c9⟩
    exact ⟨tail,by simpa using congrArg (List.cons g) c9⟩
theorem nJ (w:al) (bound:ℕ)
  (hpositive:w.cb):(w.bA bound).cb:=by
 intro g hg
 exact hpositive g ((fL w bound).mem hg)
theorem fP (w:al) (bound:ℕ)
  (hcross:bound<=w.span):
  bound<=(w.bA bound).span:=by
 induction w generalizing bound with
 | nil=>
   simpa only [bA] using hcross
 | cons g gs ih=>
   simp only [bA]
   by_cases hbg:bound<=g
   ·simp [hbg,al.span]
   ·rw [if_neg hbg]
    simp only [al.span,List.sum_cons]
    have c9:bound-g<=al.span gs:=by
     change bound-g<=gs.sum
     simp only [al.span,List.sum_cons] at hcross
     omega
    have hrec:=ih (bound-g) c9
    simp only [al.span] at hrec ⊢
    omega
theorem lq (w:al) (bound:ℕ)
  (hbound:0< bound) (hcross:bound<=w.span):
  w.bA bound≠[]:=by
 intro hempty
 have hspan:=fP w bound hcross
 rw [hempty] at hspan
 simp [al.span] at hspan
 omega
theorem jy (w:al) (bound:ℕ)
  (hbound:0< bound):
  ∀ r< (w.bA bound).length,
   (w.bA bound).dX r< bound:=by
 induction w generalizing bound with
 | nil=> simp [bA]
 | cons g gs ih=>
   simp only [bA]
   by_cases hbg:bound<=g
   ·rw [if_pos hbg]
    intro r hr
    have hr0:r=0:=by simp at hr;omega
    subst r
    simpa [al.dX] using hbound
   ·rw [if_neg hbg]
    intro r hr
    have hglt:g< bound:=Nat.lt_of_not_ge hbg
    cases r with
    | zero=> simpa [al.dX] using hbound
    | succ r=>
      have hrTail:r< (bA gs (bound-g)).length:=by
       simpa using hr
      have htailBound:0< bound-g:=by omega
      have hrec:=ih (bound-g) htailBound r hrTail
      simp only [al.dX,List.take_succ_cons,List.sum_cons]
      simp only [al.dX] at hrec
      omega
theorem j9 (w:al) (bound:ℕ):
  w.bA bound++
    w.drop (w.bA bound).length=w:=by
 induction w generalizing bound with
 | nil=> simp [bA]
 | cons g gs ih=>
   simp only [bA]
   by_cases hbg:bound<=g
   ·simp [hbg]
   ·rw [if_neg hbg]
    simp only [List.length_cons,List.drop_succ_cons,List.cons_append,
     List.cons.injEq,true_and]
    exact ih (bound-g)
def et (bound:ℕ) (block:al):Prop:=
 block≠[]/\bound<=span block/\
  ∀ r< block.length,dX block r< bound
theorem jA (w:al) (bound:ℕ)
  (hbound:0< bound) (hcross:bound<=w.span):
  et bound (w.bA bound):=by
 exact ⟨lq w bound hbound hcross,
  fP w bound hcross,
  jy w bound hbound⟩
def ob (w:al) (bound:ℕ)
  (blocks:List al):Prop:=
 blocks.flatten=w/\∀ block∈blocks,et bound block
structure gF where
 dk:List al
 a6:al
 deriving DecidableEq,Repr
def dV:ℕ->al->ℕ->gF
 | 0,w,_=> ⟨[],w⟩
 | fuel+1,w,bound=>
   if 0< bound/\bound<=span w then
    let block:=bA w bound
    let tail:=w.drop block.length
    let result:=dV fuel tail bound
    ⟨block::result.dk,result.a6⟩
   else
    ⟨[],w⟩
def dH (w:al) (bound:ℕ):gF:=
 dV w.length w bound
def gF.Valid (w:al) (bound:ℕ)
  (result:gF):Prop:=
 result.dk.flatten++result.a6=w/\
  (∀ block∈result.dk,et bound block)/\
  result.a6.span< bound
theorem lM (fuel:ℕ) (w:al) (bound:ℕ)
  (hfuel:w.length<=fuel) (hbound:0< bound):
  (dV fuel w bound).Valid w bound:=by
 induction fuel generalizing w with
 | zero=>
   have hw:w=[]:=List.eq_nil_of_length_eq_zero (by omega)
   subst w
   exact ⟨by simp [dV],by simp [dV],
    by simpa [dV,al.span] using hbound⟩
 | succ fuel ih=>
   unfold dV
   by_cases hcross:bound<=w.span
   ·rw [if_pos ⟨hbound,hcross⟩]
    let block:=w.bA bound
    let tail:=w.drop block.length
    let result:=dV fuel tail bound
    have hblock:et bound block:=by
     exact jA w bound hbound hcross
    have happend:block++tail=w:=by
     exact j9 w bound
    have hblockLength:0< block.length:=List.length_pos_iff.mpr hblock.1
    have hblockLe:block.length<=w.length:=
     (fL w bound).length_le
    have htailLength:tail.length<=fuel:=by
     dsimp [tail]
     rw [List.length_drop]
     omega
    have hresult:result.Valid tail bound:=by
     exact ih tail htailLength
    rcases hresult with ⟨hflatten,hblocks,hremainder⟩
    change
     (block::result.dk).flatten++result.a6=w/\
      (∀ b∈block::result.dk,et bound b)/\
       result.a6.span< bound
    constructor
    ·simp only [List.flatten_cons,List.append_assoc]
     rw [hflatten,happend]
    constructor
    ·intro b hb
     simp only [List.mem_cons] at hb
     rcases hb with rfl | hb
     ·exact hblock
     ·exact hblocks b hb
    ·exact hremainder
   ·rw [if_neg (by simp [hbound,hcross])]
    exact ⟨by simp,by simp,Nat.lt_of_not_ge hcross⟩
theorem ho (w:al) (bound:ℕ)
  (hbound:0< bound):
  (dH w bound).Valid w bound:=by
 exact lM w.length w bound le_rfl hbound
end al
structure lj where
 cF:ℕ
 bK:ℕ
 oA:bK<=cF
def d8 {S:Set ℕ} (e:bB S)
  (w:lj):al:=
 (List.range (w.bK+1)).map fun j=>
  a8 e (w.cF-w.bK+j)
def nf {S:Set ℕ} (e:bB S)
  (w:lj):ℕ:=
 (d8 e w).span
abbrev az:=ℕ × ℝ
def ea (L C0:ℕ) (cI:ℝ):Set ℝ:=
 Set.Icc (2*(L:ℝ)+C0) (2*(L:ℝ)+C0+cI*L)
structure fn where
 iv:ℝ
 B:ℝ
 d1:ℝ
 rho:ℝ
 cI:ℝ
 C0:ℕ
 lf:2< iv
 ot:2< B
 lY:1< d1
 mi:0< rho
 ov:rho< 1/6
 la:0< cI
structure fV where
 af:fn
 cd:ℝ
 fr:0< cd
 ld:
  cd/(af.iv+1)<=1/2
 kN:
  cd/(af.d1+1)<=1/2
 li:
  (af.iv+1)*
    au (cd/(af.iv+1))<
   1/2-3*af.rho
 nm:
  (af.iv+1)*
     au (cd/(af.iv+1))+
    (af.d1+1)*
     au (cd/(af.d1+1))<
   1-2*af.rho
structure bq where
 S:Set ℕ
 eta:ℚ
 nS:S.Infinite
 positive:∀ n,n∈S->0< n
 hasSum:HasSum (aX S) (eta:ℝ)
namespace bq
def nB (S:Set ℕ) (eta:ℚ) (hinfinite:S.Infinite)
  (hsum:HasSum (aX S) (eta:ℝ)):bq where
 S:=d2 S
 eta:=eta
 nS:=lJ hinfinite
 positive:=by
  intro n hn
  exact hn.2
 hasSum:=hsum.congr_fun fun n=>
  iS S n
end bq
structure aa where
 ar:bq
 ag:bB ar.S
 af:fn
 aC:fV
 c8:aC.af=af
 L:ℕ
 s:ℕ
 e4:ℝ
 f5:0<=e4
namespace aa
def X (W:aa):ℕ:=a4 W.L
def m (W:aa):ℕ:=W.s+1
def bH (W:aa):Finset ℕ:=
 (Finset.range (2*W.X+1)).filter fun k=>
  W.X< W.ag.a k/\W.ag.a k<=2*W.X
def ly (W:aa) (k:ℕ) (hk:W.s<=k):lj:=
 ⟨k,W.s,hk⟩
def a5 (W:aa) (k:ℕ):ℕ:=
 if hk:W.s<=k then nf W.ag (W.ly k hk) else 0
def aI (W:aa) (k:ℕ):al:=
 if hk:W.s<=k then d8 W.ag (W.ly k hk) else []
def bZ (W:aa):Set ℝ:=
 ea W.L W.af.C0 W.af.cI
def dB (W:aa):Set az:=
 {e | e.1∈W.bH/\e.2∈W.bZ}
def a2 (W:aa) (e:az):ℝ:=
 max ((W.a5 e.1:ℝ)-e.2-W.e4*W.L) 0
def ce (W:aa) (Z0:ℕ):Set az:=
 W.dB∩{e | W.a2 e<=W.m*Z0}
def dO (W:aa) (Z0:ℕ):Set az:=
 W.dB∩{e | W.m*Z0< W.a2 e}
end aa
end Erdos260
noncomputable section
open Filter Set Topology
open scoped BigOperators
namespace Erdos260
private theorem d6 (x:ℝ):
  au x=Real.binEntropy x/Real.log 2:=by
 rw [au,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
 simp only [Real.negMulLog,Real.logb]
 field_simp
 ring
theorem jC:
  ∃ p:fn,∃ aC:fV,
   aC.af=p:=by
 let p:fn:=
  {iv:=3
   B:=3
   d1:=2
   rho:=1/100
   cI:=1
   C0:=0
   lf:=by norm_num
   ot:=by norm_num
   lY:=by norm_num
   mi:=by norm_num
   ov:=by norm_num
   la:=by norm_num}
 have hEntropyContinuous:Continuous au:=by
  rw [show au=fun x=> Real.binEntropy x/Real.log 2 by
   funext x
   exact d6 x]
  exact Real.binEntropy_continuous.div_const _
 have hEntropyZero:au 0=0:=by simp [au]
 have harg:Tendsto (fun n:ℕ=> (1:ℝ)/(n:ℝ)) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
 have harg4:Tendsto (fun n:ℕ=> ((1:ℝ)/(n:ℝ))/4)
   atTop (𝓝 0):=by simpa using harg.div_const 4
 have harg3:Tendsto (fun n:ℕ=> ((1:ℝ)/(n:ℝ))/3)
   atTop (𝓝 0):=by simpa using harg.div_const 3
 have hH4:Tendsto
   (fun n:ℕ=> au (((1:ℝ)/(n:ℝ))/4))
   atTop (𝓝 0):=by
  have h:=hEntropyContinuous.continuousAt.tendsto.comp harg4
  rw [hEntropyZero] at h
  simpa [Function.comp_def] using h
 have hH3:Tendsto
   (fun n:ℕ=> au (((1:ℝ)/(n:ℝ))/3))
   atTop (𝓝 0):=by
  have h:=hEntropyContinuous.continuousAt.tendsto.comp harg3
  rw [hEntropyZero] at h
  simpa [Function.comp_def] using h
 have hinitial:Tendsto
   (fun n:ℕ=> 4*au (((1:ℝ)/(n:ℝ))/4))
   atTop (𝓝 0):=by simpa using tendsto_const_nhds.mul hH4
 have htotal:Tendsto
   (fun n:ℕ=>
    4*au (((1:ℝ)/(n:ℝ))/4)+
     3*au (((1:ℝ)/(n:ℝ))/3))
   atTop (𝓝 0):=by
  simpa using (tendsto_const_nhds.mul hH4).add
   (tendsto_const_nhds.mul hH3)
 have heventInitial:∀ᶠ n:ℕ in atTop,
   4*au (((1:ℝ)/(n:ℝ))/4)< 47/100:=
  (tendsto_order.1 hinitial).2 _ (by norm_num)
 have heventTotal:∀ᶠ n:ℕ in atTop,
   4*au (((1:ℝ)/(n:ℝ))/4)+
    3*au (((1:ℝ)/(n:ℝ))/3)< 49/50:=
  (tendsto_order.1 htotal).2 _ (by norm_num)
 obtain ⟨n,hnInitial,hnTotal,hn⟩:=
  (heventInitial.and (heventTotal.and (eventually_ge_atTop 1))).exists
 let κ:ℝ:=1/(n:ℝ)
 have hκ:0< κ:=by
  dsimp [κ]
  positivity
 let aC:fV:=
  {af:=p
   cd:=κ
   fr:=hκ
   ld:=by
    dsimp [p,κ]
    have hnpos:(0:ℝ)< n:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    field_simp
    exact_mod_cast (show 2<=n*(3+1) by omega)
   kN:=by
    dsimp [p,κ]
    have hnpos:(0:ℝ)< n:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    field_simp
    exact_mod_cast (show 2<=n*(2+1) by omega)
   li:=by
    dsimp [p,κ]
    norm_num at hnInitial ⊢
    exact hnInitial
   nm:=by
    dsimp [p,κ]
    norm_num at hnTotal ⊢
    exact hnTotal}
 exact ⟨p,aC,rfl⟩
private theorem lT (h r:ℕ) (α:ℝ)
  (hα0:0< α) (hα1:α<=1/2)
  (hr1:1<=r) (hrα:(r:ℝ)<=α*h):
  (Nat.choose (h-1) (r-1):ℝ)<=
   Real.exp ((h:ℝ)*Real.binEntropy α):=by
 have hαlt1:α< 1:=lt_of_le_of_lt hα1 (by norm_num)
 have hβ0:0< 1-α:=sub_pos.mpr hαlt1
 have hαβ:α<=1-α:=by linarith
 have hrh_real:(r:ℝ)<=h:=by nlinarith [hα1]
 have hrh:r<=h:=by exact_mod_cast hrh_real
 have hrsub:r-1<=h-1:=Nat.sub_le_sub_right hrh 1
 have hprobability:
   (Nat.choose (h-1) (r-1):ℝ)*α^(r-1)*
     (1-α)^((h-1)-(r-1))<=1:=by
  have hterm:
    α^(r-1)*(1-α)^((h-1)-(r-1))*
      (Nat.choose (h-1) (r-1):ℝ)<=
     ∑ m∈Finset.range ((h-1)+1),
      α^m*(1-α)^((h-1)-m)*
       (Nat.choose (h-1) m:ℝ):=by
   exact Finset.single_le_sum (s:=Finset.range ((h-1)+1))
    (f:=fun m=> α^m*(1-α)^((h-1)-m)*
     (Nat.choose (h-1) m:ℝ))
    (fun _ _=> by positivity) (by simpa using Nat.lt_succ_iff.mpr hrsub)
  rw [←add_pow] at hterm
  have hone:α+(1-α)=(1:ℝ):=by ring
  rw [hone,one_pow] at hterm
  simpa [mul_assoc,mul_comm,mul_left_comm] using hterm
 have hrsubα:(((r-1:ℕ):ℕ):ℝ)<=α*h:=by
  calc
   (((r-1:ℕ):ℕ):ℝ)<=(r:ℝ):=by
    exact_mod_cast Nat.sub_le r 1
   _<=α*h:=hrα
 have hlogαβ:Real.log α<=Real.log (1-α):=
  Real.strictMonoOn_log.monotoneOn hα0 hβ0 hαβ
 have hlogβ_nonpos:Real.log (1-α)<=0:=
  Real.log_nonpos hβ0.le (by linarith)
 have hcomplement_cast:
   ((((h-1)-(r-1):ℕ):ℕ):ℝ)=
    (h:ℝ)-1-((r:ℝ)-1):=by
  rw [show (h-1)-(r-1)=h-r by omega,Nat.cast_sub hrh]
  ring
 have hrsub_cast:(((r-1:ℕ):ℕ):ℝ)=(r:ℝ)-1:=by
  rw [Nat.cast_sub hr1]
  norm_num
 have hlogweight:
   -(h:ℝ)*Real.binEntropy α<=
    Real.log (α^(r-1)*(1-α)^((h-1)-(r-1))):=by
  rw [Real.log_mul (pow_ne_zero _ hα0.ne') (pow_ne_zero _ hβ0.ne'),
   Real.log_pow,Real.log_pow]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  rw [hrsub_cast,hcomplement_cast]
  nlinarith
 have hweight:
   Real.exp (-(h:ℝ)*Real.binEntropy α)<=
    α^(r-1)*(1-α)^((h-1)-(r-1)):=by
  rw [←Real.exp_log (mul_pos (pow_pos hα0 _) (pow_pos hβ0 _))]
  exact Real.exp_le_exp.mpr hlogweight
 have hmul:
   (Nat.choose (h-1) (r-1):ℝ)*
     Real.exp (-(h:ℝ)*Real.binEntropy α)<=1:=by
  calc
   _<=(Nat.choose (h-1) (r-1):ℝ)*
     (α^(r-1)*(1-α)^((h-1)-(r-1))):=by gcongr
   _=(Nat.choose (h-1) (r-1):ℝ)*α^(r-1)*
     (1-α)^((h-1)-(r-1)):=by ring
   _<=1:=hprobability
 calc
  (Nat.choose (h-1) (r-1):ℝ)=
    ((Nat.choose (h-1) (r-1):ℝ)*
      Real.exp (-(h:ℝ)*Real.binEntropy α))*
     Real.exp ((h:ℝ)*Real.binEntropy α):=by
      rw [mul_assoc,←Real.exp_add]
      ring_nf
      simp
  _<=1*Real.exp ((h:ℝ)*Real.binEntropy α):=by gcongr
  _=_:=one_mul _
def mc (z₁ z₂:ℤ × ℤ):ℤ:=z₁.1*z₂.2-z₁.2*z₂.1
def fJ (A:ℤ) (M:ℕ):Set (ℤ × ℤ):=
 {z | Int.ModEq M (A*z.1+z.2) 0}
def c1 (w:al):ℕ:=
 ((List.range w.length).map fun j=>
  2^(w.span-w.dX (j+1))).sum
def e6:al->ℝ->ℝ
 | [],μ=> μ
 | g::gs,μ=> e6 gs ((2:ℝ)^g*μ-1)
theorem ir
  (S:Set ℤ) (C J B:ℤ) (hJ:J< 0) (hB:0<=B)
  (hbound:∀ t∈S,0<=C+J*t/\C+J*t<=B):
  S.Finite/\
   (S.ncard:ℝ)<=1+(B:ℝ)/(-(J:ℝ)):=by
 let f:ℤ->ℤ:=fun t=> C+J*t
 have himage:f '' S⊆Set.Icc 0 B:=by
  rintro y ⟨t,ht,rfl⟩
  exact hbound t ht
 have hfimage:(f '' S).Finite:=
  (Set.finite_Icc 0 B).subset himage
 have hinj:Set.InjOn f S:=by
  intro x _ y _ hxy
  dsimp [f] at hxy
  apply mul_left_cancel₀ (ne_of_lt hJ)
  exact add_left_cancel hxy
 have hfinite:S.Finite:=
  Set.Finite.of_finite_image hfimage hinj
 refine ⟨hfinite,?_⟩
 by_cases hempty:S=∅
 ·rw [hempty,Set.ncard_empty]
  have hBreal:(0:ℝ)<=(B:ℝ):=by exact_mod_cast hB
  have hJreal:(0:ℝ)< -(J:ℝ):=by
   exact_mod_cast (neg_pos.mpr hJ)
  have hquot:(0:ℝ)<=(B:ℝ)/(-(J:ℝ)):=
   div_nonneg hBreal hJreal.le
  norm_num
  linarith
 ·have hnonempty:S.Nonempty:=Set.nonempty_iff_ne_empty.mpr hempty
  let s:Finset ℤ:=hfinite.toFinset
  have hsne:s.Nonempty:=by
   rcases hnonempty with ⟨t,ht⟩
   exact ⟨t,by simpa [s] using ht⟩
  let lo:ℤ:=s.min' hsne
  let hi:ℤ:=s.max' hsne
  have hlo_mem:lo∈s:=s.min'_mem hsne
  have hhi_mem:hi∈s:=s.max'_mem hsne
  have hlohi:lo<=hi:=s.min'_le hi hhi_mem
  have hsubset:s⊆Finset.Icc lo hi:=by
   intro t ht
   simp only [Finset.mem_Icc]
   exact ⟨s.min'_le t ht,s.le_max' t ht⟩
  have hcard_nat:s.card<=(Finset.Icc lo hi).card:=
   Finset.card_le_card hsubset
  rw [Int.card_Icc] at hcard_nat
  have hnonneg:0<=hi+1-lo:=by omega
  have hcard_int:(s.card:ℤ)<=hi+1-lo:=by
   have hcast:(s.card:ℤ)<=((hi+1-lo).toNat:ℤ):=by
    exact_mod_cast hcard_nat
   rwa [Int.toNat_of_nonneg hnonneg] at hcast
  have hncard_eq:S.ncard=s.card:=by
   simpa [s] using Set.ncard_eq_toFinset_card S hfinite
  have hcard_real:(S.ncard:ℝ)<=((hi+1-lo:ℤ):ℝ):=by
   rw [hncard_eq]
   exact_mod_cast hcard_int
  have hloS:lo∈S:=by simpa [s] using hlo_mem
  have hhiS:hi∈S:=by simpa [s] using hhi_mem
  have hspan_int:(-J)*(hi-lo)<=B:=by
   calc
    (-J)*(hi-lo)=
      (C+J*lo)-(C+J*hi):=by ring
    _<=B:=by
     linarith [(hbound lo hloS).2,(hbound hi hhiS).1]
  have hstep:(0:ℝ)< -(J:ℝ):=by
   exact_mod_cast (neg_pos.mpr hJ)
  have hspan_real₀:
    (-(J:ℝ))*((hi-lo:ℤ):ℝ)<=(B:ℝ):=by
   exact_mod_cast hspan_int
  have hspan_real:
    ((hi-lo:ℤ):ℝ)*(-(J:ℝ))<=(B:ℝ):=by
   simpa [mul_comm] using hspan_real₀
  have hspan_div:
    ((hi-lo:ℤ):ℝ)<=(B:ℝ)/(-(J:ℝ)):=
   (le_div_iff₀ hstep).2 hspan_real
  push_cast at hcard_real hspan_div
  linarith
theorem gH (h rMax:ℕ) (α:ℝ)
  (hh:2<=h) (hα0:0< α) (hα1:α<=1/2)
  (hr:(rMax:ℝ)<=α*h):
  ((∑ r∈Finset.Icc 1 rMax,Nat.choose (h-1) (r-1):ℕ):ℝ)<=
   (h:ℝ)^2*Real.rpow 2 ((h:ℝ)*au α):=by
 have hrMaxh_real:(rMax:ℝ)<=h:=by nlinarith [hα1]
 have hrMaxh:rMax<=h:=by exact_mod_cast hrMaxh_real
 have hrpow:Real.rpow 2 ((h:ℝ)*au α)=
   Real.exp ((h:ℝ)*Real.binEntropy α):=by
  change (2:ℝ)^((h:ℝ)*au α)=_
  rw [Real.rpow_def_of_pos (by norm_num:(0:ℝ)< 2),
   d6]
  congr 1
  field_simp
 rw [hrpow]
 calc
  ((∑ r∈Finset.Icc 1 rMax,Nat.choose (h-1) (r-1):ℕ):ℝ)=
    ∑ r∈Finset.Icc 1 rMax,
     (Nat.choose (h-1) (r-1):ℝ):=by push_cast;rfl
  _<=∑ _r∈Finset.Icc 1 rMax,
    Real.exp ((h:ℝ)*Real.binEntropy α):=by
   refine Finset.sum_le_sum fun r hrmem=> ?_
   have hrmem':r∈Finset.Icc 1 rMax:=by simpa only using hrmem
   rw [Finset.mem_Icc] at hrmem'
   have hrr:(r:ℝ)<=rMax:=by exact_mod_cast hrmem'.2
   exact lT h r α hα0 hα1 hrmem'.1 (hrr.trans hr)
  _=((Finset.Icc 1 rMax).card:ℝ)*
    Real.exp ((h:ℝ)*Real.binEntropy α):=by simp
  _<=(h:ℝ)*Real.exp ((h:ℝ)*Real.binEntropy α):=by
   gcongr
   exact_mod_cast (calc
    (Finset.Icc 1 rMax).card=rMax:=by rw [Nat.card_Icc];omega
    _<=h:=hrMaxh)
  _<=(h:ℝ)^2*Real.exp ((h:ℝ)*Real.binEntropy α):=by
   gcongr
   have h0:(0:ℝ)<=h:=by positivity
   have h1:(1:ℝ)<=h:=by exact_mod_cast (show 1<=h by omega)
   nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
theorem nI (A:ℤ) (M:ℕ) (hM:1<=M)
  (z₁ z₂:ℤ × ℤ)
  (hz₁:z₁∈fJ A M)
  (hz₂:z₂∈fJ A M):
  ∃ k:ℤ,mc z₁ z₂=(M:ℤ)*k:=by
 have _hMne:(M:ℤ)≠0:=by
  exact_mod_cast (show M≠0 by omega)
 change Int.ModEq (M:ℤ) (A*z₁.1+z₁.2) 0 at hz₁
 change Int.ModEq (M:ℤ) (A*z₂.1+z₂.2) 0 at hz₂
 have hleft:Int.ModEq (M:ℤ)
   (z₁.1*(A*z₂.1+z₂.2)) 0:=by
  simpa using (Int.ModEq.refl z₁.1).mul hz₂
 have hright:Int.ModEq (M:ℤ)
   (z₂.1*(A*z₁.1+z₁.2)) 0:=by
  simpa using (Int.ModEq.refl z₂.1).mul hz₁
 have hdet:Int.ModEq (M:ℤ) (mc z₁ z₂) 0:=by
  have h:=hleft.sub hright
  convert h using 1<;> (simp [mc]<;> ring)
 rcases (Int.modEq_iff_dvd.mp hdet.symm) with ⟨k,hk⟩
 exact ⟨k,by simpa using hk⟩
theorem oo (a c:ℤ) (b d D:ℕ)
  (hb:1<=b) (hd:1<=d) (hbD:b< 2*D) (hdD:d< 2*D)
  (hne:(a:ℚ)/b≠(c:ℚ)/d):
  1/(4*(D:ℝ)^2)<=
   |(a:ℝ)/b-(c:ℝ)/d|:=by
 have hb0:(b:ℚ)≠0:=by positivity
 have hd0:(d:ℚ)≠0:=by positivity
 have hcross:(a:ℚ)*d≠(c:ℚ)*b:=by
  intro h
  exact hne ((div_eq_div_iff hb0 hd0).2 h)
 have hz:a*(d:ℤ)-c*(b:ℤ)≠0:=by
  intro h
  apply hcross
  exact_mod_cast (sub_eq_zero.mp h)
 have hnum:(1:ℝ)<=
   |(a:ℝ)*d-(c:ℝ)*b|:=by
  exact_mod_cast Int.one_le_abs hz
 have hb_le:b<=2*D:=Nat.le_of_lt hbD
 have hd_le:d<=2*D:=Nat.le_of_lt hdD
 have hbd_nat0:b*d<=(2*D)*(2*D):=
  Nat.mul_le_mul hb_le hd_le
 have hbd_nat:b*d<=4*D^2:=by
  nlinarith [hbd_nat0]
 have hbd:(b:ℝ)*d<=4*(D:ℝ)^2:=by
  exact_mod_cast hbd_nat
 have hden_pos:(0:ℝ)< (b:ℝ)*d:=by positivity
 have hdiff:(a:ℝ)/b-(c:ℝ)/d=
   ((a:ℝ)*d-(c:ℝ)*b)/((b:ℝ)*d):=by
  field_simp
 rw [hdiff,abs_div,abs_of_pos hden_pos]
 calc
  1/(4*(D:ℝ)^2)<=1/((b:ℝ)*d):=
   one_div_le_one_div_of_le hden_pos hbd
  _<=|(a:ℝ)*d-(c:ℝ)*b|/((b:ℝ)*d):=
   (div_le_div_iff_of_pos_right hden_pos).2 hnum
theorem lA (w:al) (μ₀:ℝ)
  (hfinal:e6 w μ₀∈Set.Ioo (0:ℝ) 1):
  μ₀∈Set.Ioo
   ((c1 w:ℝ)/(2:ℝ)^w.span)
   (((c1 w:ℝ)+1)/(2:ℝ)^w.span):=by
 have hclosed (v:al) (μ:ℝ):
   e6 v μ=(2:ℝ)^v.span*μ-(c1 v:ℝ):=by
  induction v generalizing μ with
  | nil=> simp [e6,c1,al.span]
  | cons g tail ih=>
    have hmul:c1 (g::tail)=
      (2:ℕ)^al.span tail+c1 tail:=by
     simp [c1,List.range_succ_eq_map,al.span,
      al.dX,Function.comp_def,Nat.add_sub_add_left]
    rw [e6,ih,hmul]
    simp only [al.span,List.sum_cons,Nat.cast_add,Nat.cast_pow,
     Nat.cast_ofNat]
    rw [pow_add]
    ring
 rw [hclosed] at hfinal
 have hpow:(0:ℝ)< (2:ℝ)^w.span:=by positivity
 constructor
 ·rw [div_lt_iff₀ hpow]
  linarith [hfinal.1]
 ·rw [lt_div_iff₀ hpow]
  linarith [hfinal.2]
private theorem iO (C:ℝ) (hC:0< C):
  ∀ᶠ D:ℕ in atTop,
   let ell:=Nat.ceil (Real.logb 2 (4*D))
   C*(ell:ℝ)^4*Real.rpow 2 ((ell:ℝ)/8)<=Real.sqrt D:=by
 let K:ℝ:=C*625*Real.rpow 8 (1/8:ℝ)
 have hK:0< K:=by
  dsimp [K]
  positivity
 have hsmallReal:=
  (isLittleO_log_rpow_rpow_atTop (4:ℝ)
   (by norm_num:(0:ℝ)< 1/4)).bound
   (show 0< (1:ℝ)/K by positivity)
 have hsmallNat:=tendsto_natCast_atTop_atTop.eventually hsmallReal
 filter_upwards [hsmallNat,eventually_ge_atTop 3] with D hsmall hD
 dsimp only
 have hDpos:(0:ℝ)< D:=by positivity
 have hlog:1<=Real.log (D:ℝ):=by
  rw [Real.le_log_iff_exp_le hDpos]
  exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hD)
 have hlog0:0<=Real.log (D:ℝ):=le_trans (by norm_num) hlog
 have hsmall':Real.log (D:ℝ)^4<=
   (1/K)*(D:ℝ)^(1/4:ℝ):=by
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 (4:ℝ)),
   Real.norm_of_nonneg (Real.rpow_nonneg hDpos.le (1/4:ℝ))] at hsmall
  rw [←Real.rpow_natCast]
  exact hsmall
 have habsorb:K*Real.log (D:ℝ)^4<=
   (D:ℝ)^(1/4:ℝ):=by
  calc
   _<=K*((1/K)*(D:ℝ)^(1/4:ℝ)):=
    mul_le_mul_of_nonneg_left hsmall' hK.le
   _=_:=by field_simp
 have hlog2:(1/2:ℝ)<=Real.log 2:=by
  have h:=Real.log_two_gt_d9
  norm_num at h ⊢
  linarith
 have hlog2pos:(0:ℝ)< Real.log 2:=
  lt_of_lt_of_le (by norm_num) hlog2
 have hlogb_nonneg:0<=Real.logb 2 (4*D):=by
  rw [Real.logb]
  apply div_nonneg
  ·apply Real.log_nonneg
   exact_mod_cast (show 1<=4*D by omega)
  ·exact hlog2pos.le
 have hceil_lt:=Nat.ceil_lt_add_one hlogb_nonneg
 have hident:Real.logb 2 (4*(D:ℝ))=
   2+Real.log (D:ℝ)/Real.log 2:=by
  rw [Real.logb,Real.log_mul (by norm_num:(4:ℝ)≠0) hDpos.ne']
  have hlog4:Real.log (4:ℝ)=2*Real.log 2:=by
   rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
   norm_num
  rw [hlog4]
  field_simp
 have hdiv:Real.log (D:ℝ)/Real.log 2<=2*Real.log (D:ℝ):=by
  rw [div_le_iff₀ hlog2pos]
  nlinarith [mul_nonneg hlog0 (sub_nonneg.mpr hlog2)]
 have hell:((Nat.ceil (Real.logb 2 (4*D)):ℕ):ℝ)<=
   5*Real.log (D:ℝ):=by
  rw [show (4*D:ℝ)=4*(D:ℝ) by norm_num,hident] at hceil_lt ⊢
  linarith
 have hellpow:((Nat.ceil (Real.logb 2 (4*D)):ℕ):ℝ)^4<=
   625*Real.log (D:ℝ)^4:=by
  have hell0:(0:ℝ)<=(Nat.ceil (Real.logb 2 (4*D)):ℕ):=by
   positivity
  have hp:=pow_le_pow_left₀ hell0 hell 4
  nlinarith
 have hexp:
   Real.rpow 2 (((Nat.ceil (Real.logb 2 (4*D)):ℕ):ℝ)/8)<=
    Real.rpow 8 (1/8:ℝ)*(D:ℝ)^(1/8:ℝ):=by
  have harg:(((Nat.ceil (Real.logb 2 (4*D)):ℕ):ℝ)/8)<=
    (Real.logb 2 (4*(D:ℝ))+1)/8:=by
   have hc:((Nat.ceil (Real.logb 2 (4*D)):ℕ):ℝ)<
     Real.logb 2 (4*(D:ℝ))+1:=by
    simpa only [Nat.cast_ofNat,Nat.cast_mul] using hceil_lt
   linarith
  calc
   Real.rpow 2 (((Nat.ceil (Real.logb 2 (4*D)):ℕ):ℝ)/8)<=
     Real.rpow 2 ((Real.logb 2 (4*(D:ℝ))+1)/8):=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) harg
   _=Real.rpow (8*(D:ℝ)) (1/8:ℝ):=by
    change (2:ℝ)^((Real.logb 2 (4*(D:ℝ))+1)/8)=_
    rw [show (Real.logb 2 (4*(D:ℝ))+1)/8=
      (Real.logb 2 (4*(D:ℝ))+1)*(1/8:ℝ) by ring,
     Real.rpow_mul (by norm_num:(0:ℝ)<=2),
     Real.rpow_add (by norm_num:(0:ℝ)< 2),
     Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
     Real.rpow_one]
    congr 1
    ring
   _=_:=by
    change (8*(D:ℝ))^(1/8:ℝ)=
     8^(1/8:ℝ)*(D:ℝ)^(1/8:ℝ)
    exact Real.mul_rpow (by norm_num) hDpos.le
 have hpolyMul:
   C*((Nat.ceil (Real.logb 2 (4*D)):ℕ):ℝ)^4<=
    C*(625*Real.log (D:ℝ)^4):=
  mul_le_mul_of_nonneg_left hellpow hC.le
 have hexpnonneg:
   0<=Real.rpow 2 (((Nat.ceil (Real.logb 2 (4*D)):ℕ):ℝ)/8):=
  Real.rpow_nonneg (by norm_num) _
 have hpolyBoundNonneg:0<=C*(625*Real.log (D:ℝ)^4):=by
  positivity
 have hfirst:=mul_le_mul hpolyMul hexp hexpnonneg hpolyBoundNonneg
 have hmain:
   C*((Nat.ceil (Real.logb 2 (4*D)):ℕ):ℝ)^4*
     Real.rpow 2 (((Nat.ceil (Real.logb 2 (4*D)):ℕ):ℝ)/8)<=
    (D:ℝ)^(3/8:ℝ):=by
  calc
   _<=C*(625*Real.log (D:ℝ)^4)*
     (Real.rpow 8 (1/8:ℝ)*(D:ℝ)^(1/8:ℝ)):=hfirst
   _=(K*Real.log (D:ℝ)^4)*(D:ℝ)^(1/8:ℝ):=by
    dsimp [K]
    ring
   _<=(D:ℝ)^(1/4:ℝ)*(D:ℝ)^(1/8:ℝ):=
    mul_le_mul_of_nonneg_right habsorb (Real.rpow_nonneg hDpos.le _)
   _=(D:ℝ)^(3/8:ℝ):=by
    have hr:=(Real.rpow_add hDpos (1/4:ℝ) (1/8:ℝ)).symm
    norm_num at hr ⊢
    exact hr
 calc
  _<=(D:ℝ)^(3/8:ℝ):=hmain
  _<=(D:ℝ)^(1/2:ℝ):=by
   exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1<=D by omega)) (by norm_num)
  _=Real.sqrt D:=by rw [Real.sqrt_eq_rpow]
theorem nh (B c C:ℝ) (hB:2< B) (hc:0< c) (hC:0< C):
  ∃ Zstar:ℕ,∀ Z D:ℕ,
   Zstar<=Z->c*(2:ℝ)^Z<=D->
   let ell:=Nat.ceil (Real.logb 2 (4*D))
   C*(ell:ℝ)^4*
     Real.rpow 2 ((B+1)*ell*au (5/Z))<=
    Real.sqrt D:=by
 have harg:Tendsto (fun Z:ℕ=> (5:ℝ)/(Z:ℝ)) atTop (nhds 0):=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
 have hEntropyContinuous:Continuous au:=by
  rw [show au=fun x=> Real.binEntropy x/Real.log 2 by
   funext x
   exact d6 x]
  exact Real.binEntropy_continuous.div_const _
 have hEntropyZero:au 0=0:=by simp [au]
 have hEntropyTendsto:
   Tendsto (fun Z:ℕ=> au (5/(Z:ℝ))) atTop (nhds 0):=by
  change Tendsto (au ∘ fun Z:ℕ=> (5:ℝ)/(Z:ℝ))
   atTop (nhds 0)
  simpa only [hEntropyZero] using (hEntropyContinuous.tendsto 0).comp harg
 have hBplus:0< B+1:=by linarith
 let δ:ℝ:=1/(8*(B+1))
 have hδ:0< δ:=by
  dsimp [δ]
  positivity
 have hEntropySmall:
   ∀ᶠ Z:ℕ in atTop,au (5/(Z:ℝ))<=δ:=
  hEntropyTendsto.eventually (eventually_le_nhds hδ)
 obtain ⟨Dstar,hDstar⟩:=
  eventually_atTop.mp (iO C hC)
 have hScaleLarge:
   ∀ᶠ Z:ℕ in atTop,(Dstar:ℝ)<=c*(2:ℝ)^Z:=
  ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)< 2)).const_mul_atTop hc)
   |>.eventually_ge_atTop _
 obtain ⟨Zstar,hZstar⟩:=eventually_atTop.mp (hEntropySmall.and hScaleLarge)
 refine ⟨Zstar,fun Z D hZ hD=> ?_⟩
 dsimp only
 have hpair:=hZstar Z hZ
 have hDstarD_real:(Dstar:ℝ)<=D:=hpair.2.trans hD
 have hDstarD:Dstar<=D:=by exact_mod_cast hDstarD_real
 have hgeneric:=hDstar D hDstarD
 let ell:=Nat.ceil (Real.logb 2 (4*D))
 have hell0:(0:ℝ)<=ell:=by positivity
 have hcoef:(B+1)*au (5/(Z:ℝ))<=1/8:=by
  have hm:=mul_le_mul_of_nonneg_left hpair.1 hBplus.le
  calc
   _<=(B+1)*δ:=hm
   _=1/8:=by
    dsimp [δ]
    field_simp
 have hexponent:
   (B+1)*(ell:ℝ)*au (5/(Z:ℝ))<=(ell:ℝ)/8:=by
  nlinarith [mul_le_mul_of_nonneg_left hcoef hell0]
 have hrpow:
   Real.rpow 2 ((B+1)*(ell:ℝ)*au (5/(Z:ℝ)))<=
    Real.rpow 2 ((ell:ℝ)/8):=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent
 calc
  C*(ell:ℝ)^4*
    Real.rpow 2 ((B+1)*(ell:ℝ)*au (5/(Z:ℝ)))<=
   C*(ell:ℝ)^4*Real.rpow 2 ((ell:ℝ)/8):=by
    exact mul_le_mul_of_nonneg_left hrpow (by positivity)
  _<=Real.sqrt D:=by simpa [ell] using hgeneric
end Erdos260
noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos260
def bF (R:bq) (N:ℕ):ℤ:=
 R.eta.num*(2:ℤ)^N-
  (R.eta.den:ℤ)*
   ∑ n∈Finset.Icc 1 N,
    (n:ℤ)*(lx R.S n:ℤ)*(2:ℤ)^(N-n)
def gx (S:Set ℕ) (x g:ℕ):Prop:=
 0< g/\x∈S/\x+g∈S/\
  ∀ n,x< n->n< x+g->n∉S
def aS:Measure az:=
 Measure.count.prod volume
def gN (E:Set az) (eA:az->ℝ):ℝ≥0∞:=
 ∫⁻ e in E,ENNReal.ofReal (eA e) ∂aS
structure e7 (E:Set az)
  (eA:az->ℝ):Prop where
 n5:gN E eA≠⊤
namespace e7
def toReal {E:Set az} {eA:az->ℝ}
  (_h:e7 E eA):ℝ:=
 (gN E eA).toReal
theorem toReal_nonneg {E:Set az} {eA:az->ℝ}
  (h:e7 E eA):0<=h.toReal:=by
 exact ENNReal.toReal_nonneg
@[simp] theorem ofReal_toReal {E:Set az}
  {eA:az->ℝ} (h:e7 E eA):
  ENNReal.ofReal h.toReal=gN E eA:=by
 exact ENNReal.ofReal_toReal h.n5
end e7
namespace aa
theorem gi (W:aa):
  W.dB=Set.prod (W.bH:Set ℕ) W.bZ:=by
 ext e
 rfl
theorem fX (W:aa):
  MeasurableSet W.dB:=by
 rw [gi]
 exact MeasurableSet.prod W.bH.measurableSet
  (by simp [aa.bZ,ea])
theorem e8 (W:aa):
  Measurable W.a2:=by
 unfold aa.a2
 fun_prop
theorem eI (W:aa) (e:az)
  (he:e∈W.dB):
  W.a2 e<=(W.a5 e.1:ℝ):=by
 have he':e.1∈W.bH/\e.2∈W.bZ:=he
 have hTlower:
   2*(W.L:ℝ)+W.af.C0<=e.2:=he'.2.1
 have hbase:
   0<=2*(W.L:ℝ)+W.af.C0:=by positivity
 have hTnonneg:0<=e.2:=hbase.trans hTlower
 have heps:0<=W.e4*W.L:=
  mul_nonneg W.f5 (Nat.cast_nonneg _)
 unfold aa.a2
 apply max_le
 case h₁=> linarith
 case h₂=> positivity
end aa
theorem nZ {E F:Set az}
  {eA:az->ℝ} (hEF:E⊆F):
  gN E eA<=gN F eA:=by
 unfold gN
 exact lintegral_mono_set hEF
theorem fs (W:aa):
  aS W.dB≠⊤:=by
 rw [aa.gi,aS]
 have hprod:
   (Measure.count.prod volume)
     (Set.prod (W.bH:Set ℕ) W.bZ)=
    Measure.count (W.bH:Set ℕ)*volume W.bZ:=
  MeasureTheory.Measure.prod_prod _ _
 rw [hprod]
 simp only [Measure.count_apply_finset,aa.bZ,
  ea,Real.volume_Icc]
 let v:ℝ:=
  2*(W.L:ℝ)+W.af.C0+
   W.af.cI*W.L-
    (2*(W.L:ℝ)+W.af.C0)
 have hcard:(W.bH.card:ℝ≥0∞)< ⊤:=
  ENNReal.natCast_lt_top W.bH.card
 have hvol:ENNReal.ofReal v< ⊤:=ENNReal.ofReal_lt_top
 change (W.bH.card:ℝ≥0∞)*ENNReal.ofReal v≠⊤
 exact (ENNReal.mul_lt_top hcard hvol).ne
theorem ke (W:aa):
  gN W.dB W.a2≠⊤:=by
 unfold gN
 apply
  (setLIntegral_lt_top_of_le_nnreal
   (fs W) ?_).ne
 let bound:NNReal:=
  ⟨((W.bH.sum W.a5:ℕ):ℝ),by positivity⟩
 refine ⟨bound,?_⟩
 intro e he
 rw [ENNReal.ofReal_le_coe]
 change
  W.a2 e<=
   ((W.bH.sum W.a5:ℕ):ℝ)
 calc
  W.a2 e<=(W.a5 e.1:ℝ):=
   W.eI e he
  _<=((W.bH.sum W.a5:ℕ):ℝ):=by
   exact_mod_cast
    Finset.single_le_sum
     (fun i hi=> Nat.zero_le _) he.1
theorem ji (W:aa):
  e7 W.dB W.a2:=
 ⟨ke W⟩
theorem eG (W:aa) (E:Set az)
  (hE:E⊆W.dB):e7 E W.a2:=
 ⟨ne_top_of_le_ne_top (ke W) (nZ hE)⟩
def eP (W:aa) (E:Set az)
  (hE:E⊆W.dB):ℝ:=
 (eG W E hE).toReal
def kr (W:aa):ℝ:=
 (ji W).toReal
@[simp] theorem ofReal_totalMassReal (W:aa):
  ENNReal.ofReal (kr W)=
   gN W.dB W.a2:=by
 exact e7.ofReal_toReal (ji W)
@[simp] theorem weightedSupportTerm_eq_digit (S:Set ℕ) (n:ℕ):
  aX S n=
   (n:ℝ)*(lx S n:ℝ)/(2:ℝ)^n:=by
 by_cases hn:n∈S<;>
  simp [aX,lx,hn]
theorem fo (S:Set ℕ) (N:ℕ):
  ∑ n∈Finset.range (N+1),aX S n=
   ∑ n∈Finset.Icc 1 N,aX S n:=by
 rw [Finset.range_eq_Ico]
 have hinterval:Finset.Ico 0 (N+1)=Finset.Icc 0 N:=by
  ext n
  simp
 rw [hinterval,←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N),
  Finset.sum_insert (by simp)]
 simp [aX]
theorem mV (R:bq) (N:ℕ):
  ((∑ n∈Finset.Icc 1 N,
    (n:ℤ)*(lx R.S n:ℤ)*(2:ℤ)^(N-n):ℤ):ℝ)=
   (2:ℝ)^N*
    ∑ n∈Finset.Icc 1 N,aX R.S n:=by
 rw [Int.cast_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro n hn
 have hnN:n<=N:=(Finset.mem_Icc.mp hn).2
 push_cast
 rw [weightedSupportTerm_eq_digit]
 have hpow:(2:ℝ)^(N-n)*(2:ℝ)^n=(2:ℝ)^N:=by
  rw [←pow_add]
  congr 1
  omega
 field_simp
 rw [←hpow]
 ring
theorem gl (R:bq) (N:ℕ):
  (bF R N:ℝ)=
   (R.eta.den:ℝ)*(2:ℝ)^N*
    ((R.eta:ℝ)-
     ∑ n∈Finset.Icc 1 N,aX R.S n):=by
 unfold bF
 push_cast
 have hfinite:=mV R N
 push_cast at hfinite
 rw [hfinite]
 have hden:(R.eta.den:ℝ)≠0:=by positivity
 rw [Rat.cast_def]
 field_simp
def jh (R:bq) (N j:ℕ):ℝ:=
 (R.eta.den:ℝ)*(2:ℝ)^N*
  aX R.S (j+(N+1))
theorem ip (S:Set ℕ) (n:ℕ):
  0<=aX S n:=by
 rw [weightedSupportTerm_eq_digit]
 positivity
theorem od (R:bq) (N j:ℕ):
  0<=jh R N j:=by
 have hterm:
  0<=aX R.S (j+(N+1)):=by
  by_cases hmem:j+(N+1)∈R.S
  ·simp only [weightedSupportTerm_eq_digit,Nat.cast_add,Nat.cast_one]
   positivity
  ·simp [aX,hmem]
 unfold jh
 exact mul_nonneg (by positivity) hterm
def lZ (R:bq) (N j:ℕ):ℝ:=
 (R.eta.den:ℝ)*
  (((N+1:ℝ)/2)*((1:ℝ)/2)^j+
   ((1:ℝ)/2)*(j:ℝ)*((1:ℝ)/2)^j)
theorem lt (R:bq) (N j:ℕ):
  jh R N j<=lZ R N j:=by
 let n:=j+(N+1)
 have hdigit:(lx R.S n:ℝ)<=1:=by
  by_cases hn:n∈R.S<;> simp [lx,hn]
 have hpow:(2:ℝ)^n=
   (2:ℝ)^N*(2:ℝ)^(j+1):=by
  dsimp [n]
  rw [←pow_add]
  congr 1
  omega
 rw [jh,lZ,weightedSupportTerm_eq_digit]
 change
  (R.eta.den:ℝ)*2^N*((n:ℝ)*(lx R.S n:ℝ)/2^n)<=_
 calc
  (R.eta.den:ℝ)*2^N*
     ((n:ℝ)*(lx R.S n:ℝ)/2^n)<=
    (R.eta.den:ℝ)*2^N*((n:ℝ)*1/2^n):=by
   gcongr
  _=(R.eta.den:ℝ)*
    (((N+1:ℝ)/2)*((1:ℝ)/2)^j+
     ((1:ℝ)/2)*(j:ℝ)*((1:ℝ)/2)^j):=by
   rw [hpow]
   simp only [div_pow,one_pow]
   field_simp
   dsimp [n]
   push_cast
   ring
theorem ni (R:bq) (N:ℕ):
  ∃ n∈R.S,N< n:=by
 by_contra h
 push Not at h
 have hsubset:R.S⊆(Finset.range (N+1):Set ℕ):=by
  intro n hn
  simp only [Finset.coe_range,Set.mem_Iio]
  have hnle:=h n hn
  omega
 exact R.nS ((Finset.range (N+1)).finite_toSet.subset hsubset)
theorem ku (R:bq) (N:ℕ):
  bF R (N+1)=
   2*bF R N-
    (R.eta.den:ℤ)*(N+1)*(lx R.S (N+1):ℤ):=by
 have hsum:
   (∑ n∈Finset.Icc 1 (N+1),
     (n:ℤ)*(lx R.S n:ℤ)*(2:ℤ)^(N+1-n))=
    2*∑ n∈Finset.Icc 1 N,
     (n:ℤ)*(lx R.S n:ℤ)*(2:ℤ)^(N-n)+
     (N+1:ℤ)*(lx R.S (N+1):ℤ):=by
  rw [Finset.sum_Icc_succ_top (by omega)]
  have hold:
    (∑ n∈Finset.Icc 1 N,
      (n:ℤ)*(lx R.S n:ℤ)*(2:ℤ)^(N+1-n))=
     2*∑ n∈Finset.Icc 1 N,
      (n:ℤ)*(lx R.S n:ℤ)*(2:ℤ)^(N-n):=by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro n hn
   have hnN:n<=N:=(Finset.mem_Icc.mp hn).2
   have hexponent:N+1-n=(N-n)+1:=by omega
   rw [hexponent,pow_succ]
   ring
  rw [hold]
  norm_num
 unfold bF
 rw [hsum,pow_succ]
 ring
theorem kO (R:bq) (x g:ℕ)
  (hgap:gx R.S x g):
  ∀ r< g,bF R (x+r)=(2:ℤ)^r*bF R x:=by
 intro r hr
 induction r with
 | zero=> simp
 | succ r ih=>
   have hrg:r< g:=r.lt_succ_self.trans hr
   have hnotmem:x+(r+1)∉R.S:=by
    apply hgap.2.2.2 (x+(r+1))
    ·omega
    ·omega
   have hnotmem':x+r+1∉R.S:=by
    simpa [Nat.add_assoc] using hnotmem
   rw [show x+(r+1)=(x+r)+1 by omega,
    ku,ih hrg]
   simp [lx,hnotmem',pow_succ]
   ring
theorem fS (R:bq) (x g:ℕ)
  (hgap:gx R.S x g):
  bF R (x+g)=
   (2:ℤ)^g*bF R x-
    (R.eta.den:ℤ)*(x+g):=by
 have hg:0< g:=hgap.1
 have hinside:=kO R x g hgap (g-1) (by omega)
 rw [show x+g=(x+(g-1))+1 by omega,ku,
  hinside]
 have hend:x+g∈R.S:=hgap.2.2.1
 have hdigit:lx R.S (x+g)=1:=by
  simp [lx,hend]
 rw [show x+(g-1)+1=x+g by omega,hdigit]
 have hpow:(2:ℤ)^g=2*(2:ℤ)^(g-1):=by
  conv_lhs=> rw [show g=(g-1)+1 by omega,pow_succ]
  ring
 rw [hpow]
 have hcast:((x+(g-1):ℕ):ℤ)+1=(x:ℤ)+g:=by
  exact_mod_cast (show (x+(g-1))+1=x+g by omega)
 linear_combination-(R.eta.den:ℤ)*hcast
theorem ia (R:bq):
  (∀ N:ℕ,
   bF R (N+1)=
    2*bF R N-
     (R.eta.den:ℤ)*(N+1)*(lx R.S (N+1):ℤ))/\
  (∀ N:ℕ,0<=bF R N)/\
  (∀ N:ℕ,bF R N<=(R.eta.den:ℤ)*(N+2))/\
  (∀ N:ℕ,1<=bF R N):=by
 refine ⟨ku R,?_,?_,?_⟩
 ·intro N
  have c9:=(hasSum_nat_add_iff' (f:=aX R.S)
   (N+1)).mpr R.hasSum
  rw [fo] at c9
  have htail_nonneg:
    0<=(R.eta:ℝ)-
     ∑ n∈Finset.Icc 1 N,aX R.S n:=by
   rw [←c9.tsum_eq]
   simpa using c9.summable.sum_le_tsum ∅
    (fun j _=> ip R.S (j+(N+1)))
  have hcarry:0<=(bF R N:ℝ):=by
   rw [gl]
   exact mul_nonneg (by positivity) htail_nonneg
  exact_mod_cast hcarry
 ·intro N
  have c9:=(hasSum_nat_add_iff' (f:=aX R.S)
   (N+1)).mpr R.hasSum
  rw [fo] at c9
  have hscaled:=c9.mul_left
   ((R.eta.den:ℝ)*(2:ℝ)^N)
  have hgeom:=hasSum_geometric_of_norm_lt_one
   (ξ:=((1:ℝ)/2)) (by norm_num)
  have hlinear:=hasSum_coe_mul_geometric_of_norm_lt_one
   (r:=((1:ℝ)/2)) (by norm_num)
  have hmajorBase:=
   (hgeom.mul_left ((N+1:ℝ)/2)).add
    (hlinear.mul_left ((1:ℝ)/2))
  have hmajor:=hmajorBase.mul_left (R.eta.den:ℝ)
  have hle:=hscaled.summable.tsum_le_tsum
   (fun j=> by
    simpa only [jh,lZ,mul_assoc] using
     lt R N j)
   hmajor.summable
  rw [hscaled.tsum_eq,hmajor.tsum_eq] at hle
  rw [←gl] at hle
  norm_num at hle
  exact_mod_cast hle
 ·intro N
  have c9:=(hasSum_nat_add_iff' (f:=aX R.S)
   (N+1)).mpr R.hasSum
  rw [fo] at c9
  obtain ⟨n,hnS,hnN⟩:=ni R N
  let j:=n-(N+1)
  have hindex:j+(N+1)=n:=by
   dsimp [j]
   omega
  have htermpos:
    0< aX R.S (j+(N+1)):=by
   have hnpos:(0:ℝ)< n:=by
    exact_mod_cast R.positive n hnS
   rw [hindex]
   simp only [aX,hnS,if_pos]
   positivity
  have hterm_le:
    aX R.S (j+(N+1))<=
     (R.eta:ℝ)-
      ∑ n∈Finset.Icc 1 N,aX R.S n:=by
   rw [←c9.tsum_eq]
   simpa using c9.summable.sum_le_tsum {j}
    (fun i _=> ip R.S (i+(N+1)))
  have htailpos:
    0< (R.eta:ℝ)-
     ∑ n∈Finset.Icc 1 N,aX R.S n:=
   htermpos.trans_le hterm_le
  have hcarry:0< (bF R N:ℝ):=by
   rw [gl]
   exact mul_pos (by positivity) htailpos
  have hcarryInt:0< bF R N:=by exact_mod_cast hcarry
  omega
theorem mq (R:bq) (x g:ℕ)
  (hgap:gx R.S x g):
  2^(g-1)<=R.eta.den*(x+g+1):=by
 have hg:0< g:=hgap.1
 have hiterate:=kO R x g hgap (g-1) (by omega)
 have hpositive:1<=bF R x:=(ia R).2.2.2 x
 have hupper:=(ia R).2.2.1 (x+(g-1))
 have hpow_nonneg:(0:ℤ)<=(2:ℤ)^(g-1):=by positivity
 have hint:
   (2:ℤ)^(g-1)<=
    (R.eta.den:ℤ)*(x+g+1):=by
  calc
   (2:ℤ)^(g-1)<=
     (2:ℤ)^(g-1)*bF R x:=by
    nlinarith
   _=bF R (x+(g-1)):=hiterate.symm
   _<=(R.eta.den:ℤ)*((x+(g-1):ℕ)+2):=hupper
   _=(R.eta.den:ℤ)*(x+g+1):=by
    congr 1
    omega
 exact_mod_cast hint
theorem eM (Q:ℕ):
  ∃ x0:ℕ,∀ n:ℕ,x0<=n->3*Q*n< 2^(n-1):=by
 have ht:=
  (tendsto_self_mul_const_pow_of_lt_one
   (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).const_mul
   (6*(Q:ℝ))
 have hevent:∀ᶠ n:ℕ in atTop,
   (6*(Q:ℝ))*((n:ℝ)*(1/2:ℝ)^n)< 1:=
  (tendsto_order.1 ht).2 1 (by norm_num)
 obtain ⟨x0,hx0⟩:=(eventually_atTop.1 hevent)
 refine ⟨max x0 1,?_⟩
 intro n hn
 have hnx0:x0<=n:=(le_max_left x0 1).trans hn
 have hn1:1<=n:=(le_max_right x0 1).trans hn
 have h:=hx0 n hnx0
 have hquot:
   (6*(Q:ℝ)*(n:ℝ))/(2:ℝ)^n< 1:=by
  simpa only [one_div,one_mul,inv_pow,div_eq_mul_inv,mul_assoc] using h
 have hden:0< (2:ℝ)^n:=by positivity
 have h6:
   6*(Q:ℝ)*(n:ℝ)< (2:ℝ)^n:=
  (div_lt_one hden).mp hquot
 have hpow:
   (2:ℝ)^n=2*(2:ℝ)^(n-1):=by
  calc
   (2:ℝ)^n=(2:ℝ)^((n-1)+1):=by
    congr 1
    omega
   _=(2:ℝ)^(n-1)*2:=by rw [pow_succ]
   _=2*(2:ℝ)^(n-1):=by ring
 rw [hpow] at h6
 have h3:
   3*(Q:ℝ)*(n:ℝ)< (2:ℝ)^(n-1):=by
  nlinarith
 exact_mod_cast h3
theorem om:
  ∀ Q:ℕ,0< Q->∃ bR x0:ℕ,
   ∀ R:bq,R.eta.den=Q->∀ x:ℕ,x0<=x->
    ∀ g:ℕ,gx R.S x g->
     g<=Nat.log 2 x+bR:=by
 intro Q hQ
 obtain ⟨xexp,hexp⟩:=eM Q
 refine ⟨Nat.clog 2 (3*Q)+1,max xexp 1,?_⟩
 intro R hden x hx g hgap
 have hxxexp:xexp<=x:=(le_max_left xexp 1).trans hx
 have hx1:1<=x:=(le_max_right xexp 1).trans hx
 have hpower:=mq R x g hgap
 rw [hden] at hpower
 have hgapltx:g< x:=by
  by_contra hnot
  have hxg:x<=g:=Nat.le_of_not_gt hnot
  have hgexp:xexp<=g:=hxxexp.trans hxg
  have hstrict:=hexp g hgexp
  have hsum:x+g+1<=3*g:=by omega
  have hlinear:Q*(x+g+1)<=3*Q*g:=by
   have:=Nat.mul_le_mul_left Q hsum
   simpa [mul_assoc,mul_left_comm,mul_comm] using this
  exact (Nat.not_lt_of_ge (hpower.trans hlinear)) hstrict
 have hsum:x+g+1<=3*x:=by omega
 have hlinear:Q*(x+g+1)<=3*Q*x:=by
  have:=Nat.mul_le_mul_left Q hsum
  simpa [mul_assoc,mul_left_comm,mul_comm] using this
 have hpower':2^(g-1)<=3*Q*x:=hpower.trans hlinear
 have hQpow:3*Q<=2^Nat.clog 2 (3*Q):=
  Nat.le_pow_clog Nat.one_lt_two (3*Q)
 have hxpow:x< 2^(Nat.log 2 x+1):=by
  simpa [Nat.succ_eq_add_one] using
   Nat.lt_pow_succ_log_self Nat.one_lt_two x
 have hthreeQ:0< 3*Q:=Nat.mul_pos (by omega) hQ
 have hproduct:
   3*Q*x<
    2^Nat.clog 2 (3*Q)*2^(Nat.log 2 x+1):=by
  calc
   3*Q*x< 3*Q*2^(Nat.log 2 x+1):=
    Nat.mul_lt_mul_of_pos_left hxpow hthreeQ
   _<=2^Nat.clog 2 (3*Q)*2^(Nat.log 2 x+1):=
    Nat.mul_le_mul_right _ hQpow
 have hpowers:
   2^(g-1)<
    2^(Nat.clog 2 (3*Q)+(Nat.log 2 x+1)):=by
  calc
   2^(g-1)<=3*Q*x:=hpower'
   _< 2^Nat.clog 2 (3*Q)*2^(Nat.log 2 x+1):=hproduct
   _=2^(Nat.clog 2 (3*Q)+(Nat.log 2 x+1)):=by
    exact (pow_add (2:ℕ) _ _).symm
 have hexponents:
   g-1< Nat.clog 2 (3*Q)+(Nat.log 2 x+1):=
  (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hpowers
 omega
structure dF (Q:ℕ) where
 bR:ℕ
 x0:ℕ
 bound:∀ R:bq,R.eta.den=Q->∀ x:ℕ,x0<=x->
  ∀ g:ℕ,gx R.S x g->g<=Nat.log 2 x+bR
theorem fT (Q:ℕ) (hQ:0< Q):Nonempty (dF Q):=by
 obtain ⟨bR,x0,hbound⟩:=om Q hQ
 exact ⟨⟨bR,x0,hbound⟩⟩
theorem nR {ι:Type*}
  (E:Set az) (hE:MeasurableSet E)
  (eA:az->ℝ)
  (jb:az->Finset ι)
  (α:az->ι->ℝ)
  (hweight:∀ e,e∈E->0<=eA e)
  (hα:∀ e,e∈E->
   (∀ i∈jb e,0<=α e i)/\∑ i∈jb e,α e i=1):
  (∫⁻ e in E,
    ENNReal.ofReal (∑ i∈jb e,eA e*α e i)
    ∂aS)=gN E eA:=by
 classical
 unfold gN
 apply setLIntegral_congr_fun hE
 intro e he
 change ENNReal.ofReal (∑ i∈jb e,eA e*α e i)=
  ENNReal.ofReal (eA e)
 have hsum:0<=∑ i∈jb e,eA e*α e i:=
  Finset.sum_nonneg fun i hi=>
   mul_nonneg (hweight e he) ((hα e he).1 i hi)
 apply (ENNReal.ofReal_eq_ofReal_iff hsum (hweight e he)).2
 rw [←Finset.mul_sum,(hα e he).2,mul_one]
end Erdos260
noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos260
structure br where
 Q:ℕ
 kH:0< Q
 af:fn
 aC:fV
 c8:aC.af=af
 e4:ℝ
 og:0< e4
structure db where
 ar:bq
 ag:bB ar.S
 af:fn
 aC:fV
 c8:aC.af=af
 e4:ℝ
 f5:0<=e4
 aG:ℕ->aa
 du:∀ L,(aG L).L=L
 g6:∀ L,(aG L).ar=ar
 jX:∀ L n,(aG L).ag.a n=ag.a n
 d9:∀ L,(aG L).af=af
 gO:∀ L,(aG L).aC=aC
 ok:∀ L,(aG L).e4=e4
 jY:∀ L,
  (aG L).s=Nat.floor (aC.cd*(L:ℝ))
def aK (W:aa):ℝ:=
 W.af.cI*W.L
def dJ (W:aa):ℝ:=
 kr W
@[simp] theorem integratedExcess_eq_totalMassReal (W:aa):
  dJ W=kr W:=rfl
@[simp] theorem ofReal_integratedExcess (W:aa):
  ENNReal.ofReal (dJ W)=gN W.dB W.a2:=by
 exact ofReal_totalMassReal W
namespace db
def cW (F:db) (ad:br):Prop:=
 F.ar.eta.den=ad.Q/\
  F.af=ad.af/\
  F.aC=ad.aC/\
  F.e4=ad.e4
end db
def os (W:aa):ℝ≥0∞:=
 gN W.dB W.a2
theorem ds {S:Set ℕ}
  (e:bB S) (n:ℕ):n< e.a n:=by
 induction n with
 | zero=> exact e.positive 0
 | succ n ih=>
   exact lt_of_le_of_lt (Nat.succ_le_iff.mpr ih)
    (e.b8 (Nat.lt_succ_self n))
def eo {S:Set ℕ} (e:bB S) (x:ℕ):ℕ:=
 Nat.find (p:=fun n=> x< e.a n)
  ⟨x,ds e x⟩
theorem ge {S:Set ℕ} (e:bB S) (x:ℕ):
  x< e.a (eo e x):=by
 exact Nat.find_spec (p:=fun n=> x< e.a n)
  ⟨x,ds e x⟩
theorem na {S:Set ℕ} (e:bB S) (x:ℕ):
  eo e x<=x:=by
 exact Nat.find_min' (p:=fun n=> x< e.a n)
  ⟨x,ds e x⟩
  (ds e x)
theorem eH {S:Set ℕ} (e:bB S)
  (x n:ℕ) (hn:n< eo e x):e.a n<=x:=by
 by_contra hnot
 have hx:x< e.a n:=Nat.lt_of_not_ge hnot
 have hle:eo e x<=n:=
  Nat.find_min' (p:=fun n=> x< e.a n)
   ⟨x,ds e x⟩ hx
 omega
theorem cX {S:Set ℕ} (e:bB S)
  (k:ℕ):gx S (e.a k) (a8 e k):=by
 have hstep:e.a k< e.a (k+1):=e.b8 (Nat.lt_succ_self k)
 refine ⟨by simpa [a8] using Nat.sub_pos_of_lt hstep,
  ?_,?_,?_⟩
 ·exact (Set.ext_iff.mp e.lX (e.a k)).mp ⟨k,rfl⟩
 ·apply (Set.ext_iff.mp e.lX
   (e.a k+a8 e k)).mp
  refine ⟨k+1,?_⟩
  exact (Nat.add_sub_of_le hstep.le).symm
 ·intro n hkn hnk hnS
  have hnRange:n∈Set.range e.a:=
   (Set.ext_iff.mp e.lX n).mpr hnS
  rcases hnRange with ⟨j,rfl⟩
  have hkj:k< j:=(e.b8.lt_iff_lt).mp hkn
  have hjk:j< k+1:=by
   apply (e.b8.lt_iff_lt).mp
   simpa [a8,Nat.add_sub_of_le hstep.le] using hnk
  omega
theorem gV {S:Set ℕ} (e:bB S)
  (lo hi:ℕ) (hlo:lo<=hi):
  ∑ k∈Finset.Ico lo hi,a8 e k=e.a hi-e.a lo:=by
 induction hi with
 | zero=>
   have:lo=0:=by omega
   subst lo
   simp
 | succ hi ih=>
   by_cases hEq:lo=hi+1
   ·subst lo
    simp
   ·have hlohi:lo<=hi:=by omega
    rw [Finset.sum_Ico_succ_top hlohi,ih hlohi]
    have hmono:e.a lo<=e.a hi:=e.b8.monotone hlohi
    have hstep:e.a hi<=e.a (hi+1):=
     (e.b8 (Nat.lt_succ_self hi)).le
    simp only [a8]
    omega
theorem mD (W:aa) (k:ℕ) (hk:W.s<=k):
  W.a5 k=W.ag.a (k+1)-
   W.ag.a (k-W.s):=by
 rw [aa.a5,dif_pos hk]
 unfold nf d8 al.span aa.ly
 rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
 have htel:=gV W.ag (k-W.s) (k+1) (by omega)
 rw [Finset.sum_Ico_eq_sum_range] at htel
 simpa [show k+1-(k-W.s)=W.s+1 by omega] using htel
theorem nl (R:bq) (N r:ℕ)
  (hzero:∀ j,1<=j->j<=r->N+j∉R.S):
  bF R (N+r)=(2:ℤ)^r*bF R N:=by
 induction r with
 | zero=> simp
 | succ r ih=>
   have hzero':∀ j,1<=j->j<=r->N+j∉R.S:=by
    intro j hj1 hjr
    exact hzero j hj1 (hjr.trans (Nat.le_succ r))
   rw [show N+(r+1)=(N+r)+1 by omega,
    ku,ih hzero']
   have hnot:N+r+1∉R.S:=by
    simpa [Nat.add_assoc] using hzero (r+1) (by omega) (by omega)
   simp [lx,hnot,pow_succ]
   ring
theorem hW (Q xexp:ℕ)
  (hexp:∀ n:ℕ,xexp<=n->3*Q*n< 2^(n-1))
  (R:bq) (hden:R.eta.den=Q) (N:ℕ)
  (hN:max xexp 2<=N):
  ∃ n∈R.S,N< n/\n<=2*N:=by
 by_contra hnone
 have hzero:∀ j,1<=j->j<=N->N+j∉R.S:=by
  intro j hj1 hjN hmem
  apply hnone
  exact ⟨N+j,hmem,by omega,by omega⟩
 have hrun:=nl R N N hzero
 have hlower:1<=bF R N:=(ia R).2.2.2 N
 have hupper:bF R (N+N)<=
   (R.eta.den:ℤ)*((N+N)+2):=(ia R).2.2.1 (N+N)
 have hpowInt:(2:ℤ)^N<=bF R (N+N):=by
  rw [hrun]
  have hpnonneg:(0:ℤ)<=(2:ℤ)^N:=by positivity
  nlinarith
 have hpow:2^N<=Q*(2*N+2):=by
  rw [hden] at hupper
  have:=hpowInt.trans hupper
  have hnat:2^N<=Q*(N+N+2):=by
   exact_mod_cast this
  simpa [two_mul] using hnat
 have hlinear:Q*(2*N+2)<=3*Q*N:=by
  have hbase:2*N+2<=3*N:=by
   have:2<=N:=(le_max_right xexp 2).trans hN
   omega
  have:=Nat.mul_le_mul_left Q hbase
  simpa [mul_assoc,mul_left_comm,mul_comm] using this
 have hstrict:=hexp N ((le_max_left xexp 2).trans hN)
 have hpred_le:2^(N-1)<=2^N:=
  Nat.pow_le_pow_right (by omega) (Nat.sub_le N 1)
 omega
theorem gn (A:ℕ):
  ∃ L0:ℕ,∀ L:ℕ,L0<=L->A*L^2< 2^L:=by
 have ht:=(tendsto_pow_const_div_const_pow_of_one_lt 2
  (show (1:ℝ)< 2 by norm_num)).const_mul (A:ℝ)
 have ht0:Tendsto
   (fun L:ℕ=> (A:ℝ)*((L:ℝ)^2/(2:ℝ)^L))
   atTop (nhds 0):=by
  simpa using ht
 have hevent:∀ᶠ L:ℕ in atTop,
   (A:ℝ)*((L:ℝ)^2/(2:ℝ)^L)< 1:=
  (tendsto_order.1 ht0).2 1 (by norm_num)
 obtain ⟨L0,hL0⟩:=eventually_atTop.1 hevent
 refine ⟨L0,?_⟩
 intro L hL
 have h:=hL0 L hL
 have hpow:(0:ℝ)< (2:ℝ)^L:=by positivity
 have hreal:(A:ℝ)*(L:ℝ)^2< (2:ℝ)^L:=by
  apply (div_lt_one hpow).mp
  simpa [mul_div_assoc] using h
 exact_mod_cast hreal
theorem k0 (W:aa):
  W.bH=Finset.Ico (eo W.ag W.X)
   (eo W.ag (2*W.X)):=by
 classical
 let i:=eo W.ag W.X
 let j:=eo W.ag (2*W.X)
 have hi:W.X< W.ag.a i:=ge _ _
 have hj:2*W.X< W.ag.a j:=ge _ _
 have hjle:j<=2*W.X:=na _ _
 ext k
 simp only [aa.bH,Finset.mem_filter,Finset.mem_range,
  Finset.mem_Ico]
 constructor
 ·rintro ⟨_,hkX,hk2X⟩
  have hik:i<=k:=by
   by_contra hnot
   have hle:=eH W.ag W.X k
    (Nat.lt_of_not_ge hnot)
   omega
  have hkj:k< j:=by
   by_contra hnot
   have hjk:j<=k:=Nat.le_of_not_gt hnot
   have:=W.ag.b8.monotone hjk
   omega
  exact ⟨hik,hkj⟩
 ·rintro ⟨hik,hkj⟩
  have hkX:W.X< W.ag.a k:=
   hi.trans_le (W.ag.b8.monotone hik)
  have hk2X:W.ag.a k<=2*W.X:=
   eH W.ag (2*W.X) k hkj
  exact ⟨by omega,hkX,hk2X⟩
theorem mn (n:ℕ):n<=2^n:=by
 induction n with
 | zero=> simp
 | succ n ih=>
   rw [pow_succ]
   have hone:1<=2^n:=Nat.one_le_pow n 2 (by omega)
   omega
theorem k3 (W:aa) (k:ℕ)
  (hk:W.s<=k):
  W.a5 k=
   ∑ r∈Finset.range W.m,
    a8 W.ag (k-W.s+r):=by
 rw [aa.a5,dif_pos hk]
 unfold nf d8 al.span aa.ly
 rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
 rfl
theorem lU (W:aa) (i j:ℕ)
  (hanchors:W.bH=Finset.Ico i j)
  (hsi:W.s<=i) (hij0:i<=j) (hwidth:W.s<=j-i):
  W.m*(W.ag.a (j-W.s)-W.ag.a i)<=
   ∑ k∈W.bH,W.a5 k:=by
 have hij:i<=j-W.s:=by omega
 have hcentral:=gV W.ag i (j-W.s) hij
 rw [hanchors]
 calc
  W.m*(W.ag.a (j-W.s)-W.ag.a i)=
    ∑ r∈Finset.range W.m,
     ∑ t∈Finset.Ico i (j-W.s),a8 W.ag t:=by
   rw [←hcentral]
   simp [aa.m,mul_comm]
  _<=∑ r∈Finset.range W.m,
     ∑ k∈Finset.Ico i j,
      a8 W.ag (k-W.s+r):=by
   apply Finset.sum_le_sum
   intro r hr
   have hrs:r<=W.s:=by
    simpa [aa.m] using (Finset.mem_range.mp hr)
   have hshift:
     (∑ k∈Finset.Ico i j,
       a8 W.ag (k-W.s+r))=
      ∑ t∈Finset.Ico (i-W.s+r) (j-W.s+r),
       a8 W.ag t:=by
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range]
    have hlen:
      (j-W.s+r)-(i-W.s+r)=j-i:=by omega
    rw [hlen]
    apply Finset.sum_congr rfl
    intro q hq
    have harg:i+q-W.s+r=i-W.s+r+q:=by omega
    rw [harg]
   rw [hshift]
   apply Finset.sum_le_sum_of_subset
   exact Finset.Ico_subset_Ico (by omega) (by omega)
  _=∑ k∈Finset.Ico i j,W.a5 k:=by
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro k hk
   rw [k3 W k]
   exact hsi.trans (Finset.mem_Ico.mp hk).1
theorem g8 {S:Set ℕ} (e:bB S)
  (lo hi G:ℕ) (hlo:lo<=hi)
  (hgap:∀ k∈Finset.Ico lo hi,a8 e k<=G):
  e.a hi-e.a lo<=(hi-lo)*G:=by
 rw [←gV e lo hi hlo]
 calc
  (∑ k∈Finset.Ico lo hi,a8 e k)<=
    ∑ _k∈Finset.Ico lo hi,G:=Finset.sum_le_sum hgap
  _=(hi-lo)*G:=by simp
theorem np (Q:ℕ) (hQ:0< Q)
  (C:ℝ) (hC:0< C):
  ∃ K:ℝ,0< K/\∃ L0:ℕ,∀ W:aa,
   W.ar.eta.den=Q->L0<=W.L->
   (W.s:ℝ)<=C*W.L->
    ((W.m*W.X:ℕ):ℝ)<=
     (∑ k∈W.bH,W.a5 k:ℕ)+
      K*(W.s+1)*(W.L:ℝ)^2:=by
 obtain ⟨bR,x0,hgap⟩:=om Q hQ
 obtain ⟨xexp,hexp⟩:=eM Q
 let cN:=Nat.ceil C
 let K0:=(cN+1)*(bR+2)
 obtain ⟨Lquad,hquad⟩:=gn (4*K0)
 let L0:=max Lquad (max (max xexp x0+2) 4)
 refine ⟨(K0:ℝ),by positivity,L0,?_⟩
 intro W hden hL hs
 have hL':max Lquad (max (max xexp x0+2) 4)<=W.L:=by
  simpa [L0] using hL
 have hLquad:Lquad<=W.L:=(le_max_left _ _).trans hL'
 have hLbase:max xexp x0+2<=W.L:=
  (le_max_left _ 4).trans ((le_max_right Lquad _).trans hL')
 have hL4:4<=W.L:=
  (le_max_right (max xexp x0+2) 4).trans
   ((le_max_right Lquad _).trans hL')
 let H:=2^(W.L-2)
 have hHpos:0< H:=by positivity
 have hxexpH:max xexp 2<=H:=by
  have hself:=mn (W.L-2)
  dsimp [H]
  omega
 have hx0H:x0<=H:=by
  have hself:=mn (W.L-2)
  dsimp [H]
  omega
 have hX:W.X=4*H:=by
  unfold aa.X a4
  dsimp [H]
  calc
   2^W.L=2^((W.L-2)+2):=by
    congr 1
    omega
   _=2^(W.L-2)*2^2:=pow_add _ _ _
   _=4*2^(W.L-2):=by ring
 obtain ⟨nv,hnvS,hnvLower,hnvUpper⟩:=
  hW Q xexp hexp W.ar hden H hxexpH
 have hnvRange:nv∈Set.range W.ag.a:=
  (Set.ext_iff.mp W.ag.lX nv).mpr hnvS
 rcases hnvRange with ⟨v,hv⟩
 have hvLower:H< W.ag.a v:=by simpa [hv] using hnvLower
 have hvUpper:W.ag.a v<=2*H:=by simpa [hv] using hnvUpper
 have hxexp2H:max xexp 2<=2*H:=hxexpH.trans (by omega)
 obtain ⟨nu,hnuS,hnuLower,hnuUpper⟩:=
  hW Q xexp hexp W.ar hden (2*H) hxexp2H
 have hnuRange:nu∈Set.range W.ag.a:=
  (Set.ext_iff.mp W.ag.lX nu).mpr hnuS
 rcases hnuRange with ⟨u,hu⟩
 have huLower:2*H< W.ag.a u:=by simpa [hu] using hnuLower
 have huUpper:W.ag.a u<=4*H:=by
  calc
   W.ag.a u=nu:=hu
   _<=2*(2*H):=hnuUpper
   _=4*H:=by ring
 let i:=eo W.ag W.X
 let j:=eo W.ag (2*W.X)
 have hi:W.X< W.ag.a i:=ge _ _
 have hj:2*W.X< W.ag.a j:=ge _ _
 have hv_i:v< i:=by
  by_contra hnot
  have hiv:i<=v:=Nat.le_of_not_gt hnot
  have hmono:=W.ag.b8.monotone hiv
  omega
 have hu_i:u< i:=by
  by_contra hnot
  have hiu:i<=u:=Nat.le_of_not_gt hnot
  have hmono:=W.ag.b8.monotone hiu
  omega
 have hiPos:0< i:=by omega
 have hprevX:W.ag.a (i-1)<=W.X:=
  eH W.ag W.X (i-1) (by omega)
 have huPrev:u<=i-1:=by omega
 have hprevLower:2*H< W.ag.a (i-1):=
  huLower.trans_le (W.ag.b8.monotone huPrev)
 have hprevGap0:=hgap W.ar hden (W.ag.a (i-1))
  (by omega) (a8 W.ag (i-1))
  (cX W.ag (i-1))
 have hlogPrev:Nat.log 2 (W.ag.a (i-1))<=W.L:=by
  calc
   Nat.log 2 (W.ag.a (i-1))<=Nat.log 2 W.X:=
    Nat.log_mono_right hprevX
   _=W.L:=by
    simp [aa.X,a4,Nat.log_pow]
 let G:=W.L+1+bR
 have hprevGap:a8 W.ag (i-1)<=G:=by
  dsimp [G]
  omega
 have hprevStep:W.ag.a (i-1)< W.ag.a i:=by
  apply W.ag.b8
  omega
 have haiSplit:
   W.ag.a i=W.ag.a (i-1)+
    a8 W.ag (i-1):=by
  rw [a8,show i-1+1=i by omega,
   Nat.add_sub_of_le hprevStep.le]
 have haiUpper:W.ag.a i<=W.X+G:=by omega
 have hGapIJ:∀ t∈Finset.Ico i j,a8 W.ag t<=G:=by
  intro t ht
  have hit:i<=t:=(Finset.mem_Ico.mp ht).1
  have htj:t< j:=(Finset.mem_Ico.mp ht).2
  have hatLower:W.X< W.ag.a t:=
   hi.trans_le (W.ag.b8.monotone hit)
  have hatUpper:W.ag.a t<=2*W.X:=
   eH W.ag (2*W.X) t htj
  have hgb:=hgap W.ar hden (W.ag.a t) (by omega)
   (a8 W.ag t) (cX W.ag t)
  have hlog:Nat.log 2 (W.ag.a t)<=W.L+1:=by
   calc
    Nat.log 2 (W.ag.a t)<=Nat.log 2 (2*W.X):=
     Nat.log_mono_right hatUpper
    _=W.L+1:=by
     rw [show 2*W.X=2^(W.L+1) by
      simp [aa.X,a4,pow_succ,mul_comm],
      Nat.log_pow (by omega)]
  dsimp [G]
  omega
 have hCceil:C<=(cN:ℝ):=by
  simpa [cN] using (Nat.le_ceil C)
 have hsNat:W.s<=cN*W.L:=by
  have hsReal:(W.s:ℝ)<=((cN*W.L:ℕ):ℝ):=by
   calc
    (W.s:ℝ)<=C*(W.L:ℝ):=hs
    _<=(cN:ℝ)*(W.L:ℝ):=
     mul_le_mul_of_nonneg_right hCceil (Nat.cast_nonneg _)
    _=((cN*W.L:ℕ):ℝ):=by norm_num
  exact_mod_cast hsReal
 have hmLe:W.m<=(cN+1)*W.L:=by
  dsimp [aa.m]
  nlinarith
 have hGLe:G<=(bR+2)*W.L:=by
  have hL1:1<=W.L:=by omega
  have hCmul:bR<=bR*W.L:=by
   calc
    bR=bR*1:=by simp
    _<=bR*W.L:=Nat.mul_le_mul_left bR hL1
  calc
   G=W.L+1+bR:=rfl
   _<=W.L+W.L+bR*W.L:=by omega
   _=(bR+2)*W.L:=by ring
 have hmG:W.m*G<=K0*W.L^2:=by
  calc
   W.m*G<=((cN+1)*W.L)*((bR+2)*W.L):=
    Nat.mul_le_mul hmLe hGLe
   _=K0*W.L^2:=by simp [K0];ring
 have hpoly:4*K0*W.L^2< W.X:=by
  simpa [aa.X,a4] using hquad W.L hLquad
 have hfourSmall:4*(K0*W.L^2)< 4*H:=by
  calc
   4*(K0*W.L^2)=4*K0*W.L^2:=by ring
   _< W.X:=hpoly
   _=4*H:=hX
 have hKsmall:K0*W.L^2< H:=by omega
 have hmGsmall:W.m*G< H:=hmG.trans_lt hKsmall
 have hsGsmall:W.s*G< H:=by
  have hsm:W.s<=W.m:=by simp [aa.m]
  exact (Nat.mul_le_mul_right G hsm).trans_lt hmGsmall
 have hGapVI:∀ t∈Finset.Ico v i,a8 W.ag t<=G:=by
  intro t ht
  have hvt:v<=t:=(Finset.mem_Ico.mp ht).1
  have hti:t< i:=(Finset.mem_Ico.mp ht).2
  have hatLower:H< W.ag.a t:=
   hvLower.trans_le (W.ag.b8.monotone hvt)
  have hatUpper:W.ag.a t<=W.X:=
   eH W.ag W.X t hti
  have hgb:=hgap W.ar hden (W.ag.a t) (by omega)
   (a8 W.ag t) (cX W.ag t)
  have hlog:Nat.log 2 (W.ag.a t)<=W.L:=by
   calc
    Nat.log 2 (W.ag.a t)<=Nat.log 2 W.X:=
     Nat.log_mono_right hatUpper
    _=W.L:=by
     simp [aa.X,a4,Nat.log_pow]
  dsimp [G]
  omega
 have hi_s:W.s< i:=by
  by_contra hnot
  have his:i<=W.s:=Nat.le_of_not_gt hnot
  have hsum:=g8 W.ag v i G hv_i.le hGapVI
  have hmul:(i-v)*G<=W.s*G:=
   Nat.mul_le_mul_right G (by omega)
  have hdifflower:2*H< W.ag.a i-W.ag.a v:=by
   rw [hX] at hi
   omega
  omega
 have hGsmall:G< H:=by
  have hGm:G<=W.m*G:=by
   have hmpos:1<=W.m:=by simp [aa.m]
   simpa using Nat.mul_le_mul_right G hmpos
  exact hGm.trans_lt hmGsmall
 have hai2X:W.ag.a i<=2*W.X:=by
  rw [hX] at haiUpper ⊢
  omega
 have hij:i< j:=by
  by_contra hnot
  have hji:j<=i:=Nat.le_of_not_gt hnot
  have hmono:=W.ag.b8.monotone hji
  omega
 have hwidth:W.s< j-i:=by
  by_contra hnot
  have hjiS:j-i<=W.s:=Nat.le_of_not_gt hnot
  have hsum:=g8 W.ag i j G hij.le hGapIJ
  have hmul:(j-i)*G<=W.s*G:=
   Nat.mul_le_mul_right G hjiS
  have hdifflower:H< W.ag.a j-W.ag.a i:=by
   rw [hX] at hj haiUpper
   omega
  omega
 have hanchors:W.bH=Finset.Ico i j:=
  k0 W
 have hcentral:=lU W i j hanchors hi_s.le hij.le
  (Nat.le_of_lt hwidth)
 have hi_jsub:i<=j-W.s:=by omega
 have htailGap:∀ t∈Finset.Ico (j-W.s) j,
   a8 W.ag t<=G:=by
  intro t ht
  apply hGapIJ t
  exact Finset.mem_Ico.mpr
   ⟨hi_jsub.trans (Finset.mem_Ico.mp ht).1,
    (Finset.mem_Ico.mp ht).2⟩
 have c9:=g8 W.ag (j-W.s) j G
  (by omega) htailGap
 have htailMul:(j-(j-W.s))*G<=W.s*G:=by
  apply Nat.mul_le_mul_right
  omega
 have hajSplit:W.ag.a j=W.ag.a (j-W.s)+
   (W.ag.a j-W.ag.a (j-W.s)):=by
  exact (Nat.add_sub_of_le
   (W.ag.b8.monotone (by omega))).symm
 have hacenterSplit:W.ag.a (j-W.s)=W.ag.a i+
   (W.ag.a (j-W.s)-W.ag.a i):=by
  exact (Nat.add_sub_of_le
   (W.ag.b8.monotone hi_jsub)).symm
 have hmG_eq:W.m*G=W.s*G+G:=by
  simp [aa.m]
  ring
 have hcoordinate:W.X<=
   (W.ag.a (j-W.s)-W.ag.a i)+W.m*G:=by
  omega
 have hmulCoordinate:=Nat.mul_le_mul_left W.m hcoordinate
 have hboundary:W.m*(W.m*G)<=W.m*(K0*W.L^2):=
  Nat.mul_le_mul_left W.m hmG
 have hnat:W.m*W.X<=
   (∑ k∈W.bH,W.a5 k)+
    K0*W.m*W.L^2:=by
  calc
   W.m*W.X<=W.m*
     ((W.ag.a (j-W.s)-W.ag.a i)+W.m*G):=
    hmulCoordinate
   _=W.m*(W.ag.a (j-W.s)-W.ag.a i)+
     W.m*(W.m*G):=by ring
   _<=(∑ k∈W.bH,W.a5 k)+
     W.m*(K0*W.L^2):=Nat.add_le_add hcentral hboundary
   _=(∑ k∈W.bH,W.a5 k)+
     K0*W.m*W.L^2:=by ring
 exact_mod_cast hnat
theorem iV (W:aa):
  gN W.dB W.a2=
   ∫⁻ T in W.bZ,
    ∑ k∈W.bH,ENNReal.ofReal (W.a2 (k,T)) ∂volume:=by
 unfold gN aS
 rw [aa.gi]
 change (∫⁻ e:az,
   ENNReal.ofReal (W.a2 e) ∂
    (Measure.count.prod volume).restrict
     (Set.prod (W.bH:Set ℕ) W.bZ))=_
 have hmeasure:
   (Measure.count.prod volume).restrict
     (Set.prod (W.bH:Set ℕ) W.bZ)=
    (Measure.count.restrict (W.bH:Set ℕ)).prod
     (volume.restrict W.bZ):=
  (Measure.prod_restrict (μ:=Measure.count) (ν:=volume)
   (W.bH:Set ℕ) W.bZ).symm
 rw [hmeasure]
 rw [MeasureTheory.lintegral_prod_symm]
 ·apply lintegral_congr
  intro T
  rw [MeasureTheory.lintegral_finset]
  simp
 ·exact (W.e8.ennreal_ofReal.aemeasurable)
theorem h9 (W:aa) (A:ℝ)
  (hA:0<=A)
  (hlower:∀ T∈W.bZ,
   A<=∑ k∈W.bH,W.a2 (k,T)):
  A*aK W<=dJ W:=by
 have hlength:0<=aK W:=
  mul_nonneg W.af.la.le (Nat.cast_nonneg _)
 have hmass:ENNReal.ofReal (A*aK W)<=
   gN W.dB W.a2:=by
  rw [iV]
  rw [ENNReal.ofReal_mul hA]
  calc
   ENNReal.ofReal A*ENNReal.ofReal (aK W)=
     ∫⁻ _T in W.bZ,ENNReal.ofReal A ∂volume:=by
    rw [MeasureTheory.setLIntegral_const]
    congr 1
    simp [aa.bZ,ea,Real.volume_Icc,
     aK]
   _<=∫⁻ T in W.bZ,
     ∑ k∈W.bH,ENNReal.ofReal (W.a2 (k,T)) ∂volume:=by
    apply setLIntegral_mono'
     (by simp [aa.bZ,ea])
    intro T hT
    rw [←ENNReal.ofReal_sum_of_nonneg]
    ·exact ENNReal.ofReal_le_ofReal (hlower T hT)
    ·intro k hk
     exact le_max_right _ _
 have hleftTop:ENNReal.ofReal (A*aK W)≠⊤:=
  ENNReal.ofReal_ne_top
 have hrightTop:gN W.dB W.a2≠⊤:=
  ke W
 have hreal:=(ENNReal.toReal_le_toReal hleftTop hrightTop).2 hmass
 rw [ENNReal.toReal_ofReal (mul_nonneg hA hlength)] at hreal
 simpa [dJ,kr,e7.toReal] using hreal
theorem gb (W:aa):
  W.bH.card<=cs W.ar.S W.X:=by
 classical
 let a:ℕ->ℕ:=W.ag.a
 have ha_strict:StrictMono a:=W.ag.b8
 have ha_range:Set.range a=W.ar.S:=W.ag.lX
 have hsubset:W.bH.image a⊆
   (Finset.Ioc W.X (2*W.X)).filter (fun n=> n∈W.ar.S):=by
  rw [Finset.image_subset_iff]
  intro k hk
  simp only [aa.bH,Finset.mem_filter,Finset.mem_range] at hk
  simp only [Finset.mem_filter,Finset.mem_Ioc]
  refine ⟨⟨by simpa [a] using hk.2.1,by simpa [a] using hk.2.2⟩,?_⟩
  have hmem:a k∈Set.range a:=⟨k,rfl⟩
  rw [ha_range] at hmem
  exact hmem
 calc
  W.bH.card=(W.bH.image a).card:=
   (Finset.card_image_of_injective W.bH ha_strict.injective).symm
  _<=((Finset.Ioc W.X (2*W.X)).filter
    (fun n=> n∈W.ar.S)).card:=Finset.card_le_card hsubset
  _=cs W.ar.S W.X:=by rfl
theorem gK (K:ℝ):
  ∃ L0:ℕ,∀ L:ℕ,L0<=L->
   K*(L:ℝ)^2< (1/8:ℝ)*(2:ℝ)^L:=by
 have ht:=(tendsto_pow_const_div_const_pow_of_one_lt 2
  (show (1:ℝ)< 2 by norm_num)).const_mul K
 have ht0:Tendsto
   (fun L:ℕ=> K*((L:ℝ)^2/(2:ℝ)^L))
   atTop (nhds 0):=by
  simpa using ht
 have hevent:∀ᶠ L:ℕ in atTop,
   K*((L:ℝ)^2/(2:ℝ)^L)< (1/8:ℝ):=
  (tendsto_order.1 ht0).2 (1/8) (by norm_num)
 obtain ⟨L0,hL0⟩:=eventually_atTop.1 hevent
 refine ⟨L0,?_⟩
 intro L hL
 have h:=hL0 L hL
 have hpow:(0:ℝ)< (2:ℝ)^L:=by positivity
 apply (div_lt_iff₀ hpow).mp
 simpa [mul_div_assoc] using h
theorem nW (Q:ℕ) (hQ:0< Q)
  (p:fn) (aC:fV)
  (_hstructural:aC.af=p):
  ∃ ε cLower deltaLower:ℝ,
   0< ε/\0< cLower/\0< deltaLower/\
   ∃ L0:ℕ,∀ W:aa,∀ δ:ℝ,
    W.ar.eta.den=Q->W.af=p->
    W.aC=aC->W.e4=ε->
    W.s=Nat.floor (aC.cd*(W.L:ℝ))->
    L0<=W.L->0< δ->δ<=deltaLower->
    (cs W.ar.S W.X:ℝ)<=δ*W.X->
    cLower*W.m*W.X*aK W<=dJ W:=by
 let C:=aC.cd+1
 have hC:0< C:=by dsimp [C];linarith [aC.fr]
 obtain ⟨K,hK,Lwindow,hwindow⟩:=np Q hQ C hC
 obtain ⟨Lasym,hasym⟩:=gK K
 let D:ℝ:=3+p.cI+p.C0
 have hD:0< D:=by
  dsimp [D]
  linarith [p.la]
 let deltaLower:=aC.cd/(8*D)
 have hdeltaLower:0< deltaLower:=by
  dsimp [deltaLower]
  exact div_pos aC.fr (mul_pos (by norm_num) hD)
 let L0:=max Lwindow (max Lasym 1)
 refine ⟨1,1/2,deltaLower,by norm_num,by norm_num,
  hdeltaLower,L0,?_⟩
 intro W δ hden hWp hWentropy hWepsilon hsEq hL hδ hδupper hsparse
 have hL':max Lwindow (max Lasym 1)<=W.L:=by
  simpa [L0] using hL
 have hLwindow:Lwindow<=W.L:=(le_max_left _ _).trans hL'
 have hLasym:Lasym<=W.L:=
  (le_max_left _ 1).trans ((le_max_right Lwindow _).trans hL')
 have hL1:1<=W.L:=
  (le_max_right Lasym 1).trans ((le_max_right Lwindow _).trans hL')
 have hkLnonneg:0<=aC.cd*(W.L:ℝ):=
  mul_nonneg aC.fr.le (Nat.cast_nonneg _)
 have hsC:(W.s:ℝ)<=C*(W.L:ℝ):=by
  rw [hsEq]
  calc
   ((Nat.floor (aC.cd*(W.L:ℝ)):ℕ):ℝ)<=
     aC.cd*(W.L:ℝ):=Nat.floor_le hkLnonneg
   _<=C*(W.L:ℝ):=by
    dsimp [C]
    calc
     aC.cd*(W.L:ℝ)<=
       aC.cd*W.L+1*W.L:=
      le_add_of_nonneg_right (by positivity)
     _=(aC.cd+1)*W.L:=by ring
 have hcount:=hwindow W hden hLwindow hsC
 have hboundary:K*(W.L:ℝ)^2<=(1/8:ℝ)*W.X:=by
  have h:=(hasym W.L hLasym).le
  simpa [aa.X,a4] using h
 have hmnonneg:(0:ℝ)<=W.m:=by positivity
 have hspanLower:
   (7/8:ℝ)*W.m*W.X<=
    (∑ k∈W.bH,W.a5 k:ℕ):=by
  have hboundaryMul:
    K*(W.s+1:ℕ)*(W.L:ℝ)^2<=
     (1/8:ℝ)*W.m*W.X:=by
   have:=mul_le_mul_of_nonneg_left hboundary hmnonneg
   calc
    K*(W.s+1:ℕ)*(W.L:ℝ)^2=
      (W.m:ℝ)*(K*(W.L:ℝ)^2):=by
     simp [aa.m]
     ring
    _<=(W.m:ℝ)*((1/8:ℝ)*W.X):=this
    _=(1/8:ℝ)*W.m*W.X:=by ring
  have hmXnonneg:(0:ℝ)<=W.m*W.X:=by positivity
  simp only [Nat.cast_add,Nat.cast_one] at hboundaryMul
  push_cast at hcount
  calc
   (7/8:ℝ)*W.m*W.X=
     (W.m:ℝ)*W.X-(1/8:ℝ)*W.m*W.X:=by ring
   _<=(W.m:ℝ)*W.X-
     K*((W.s:ℝ)+1)*(W.L:ℝ)^2:=
    sub_le_sub_left hboundaryMul _
   _<=∑ k∈W.bH,(W.a5 k:ℝ):=by
    exact (sub_le_iff_le_add).2 hcount
   _=((∑ k∈W.bH,W.a5 k:ℕ):ℝ):=by
    push_cast
    rfl
 have hfloorLower:aC.cd*(W.L:ℝ)< (W.m:ℝ):=by
  have h:=Nat.lt_floor_add_one (aC.cd*(W.L:ℝ))
  rw [←hsEq] at h
  simpa [aa.m] using h
 have hanchor:(W.bH.card:ℝ)<=δ*W.X:=by
  calc
   (W.bH.card:ℝ)<=cs W.ar.S W.X:=by
    exact_mod_cast gb W
   _<=δ*W.X:=hsparse
 have hdeltaD:δ*D<=aC.cd/8:=by
  calc
   δ*D<=deltaLower*D:=
    mul_le_mul_of_nonneg_right hδupper hD.le
   _=aC.cd/8:=by
    dsimp [deltaLower]
    field_simp
 have hpointwise:∀ T∈W.bZ,
   (1/2:ℝ)*W.m*W.X<=
    ∑ k∈W.bH,W.a2 (k,T):=by
  intro T hT
  have hTupper:
    T<=2*(W.L:ℝ)+p.C0+p.cI*W.L:=by
   exact hT.2.trans_eq (by rw [hWp])
  have hC0mul:(p.C0:ℝ)<=p.C0*(W.L:ℝ):=by
   have hnat:p.C0<=p.C0*W.L:=by
    calc
     p.C0=p.C0*1:=by simp
     _<=p.C0*W.L:=Nat.mul_le_mul_left p.C0 hL1
   exact_mod_cast hnat
  have hTU:T+W.e4*W.L<=D*W.L:=by
   rw [hWepsilon]
   dsimp [D]
   nlinarith
  have hTnonneg:0<=T:=by
   have hTlower:=hT.1
   have hbase:(0:ℝ)<=
     2*W.L+W.af.C0:=by positivity
   exact hbase.trans hTlower
  have hTU_nonneg:0<=T+W.e4*W.L:=by
   rw [hWepsilon]
   positivity
  have hDWLnonneg:0<=D*(W.L:ℝ):=
   mul_nonneg hD.le (Nat.cast_nonneg _)
  have hloss:(W.bH.card:ℝ)*
    (T+W.e4*W.L)<=(1/8:ℝ)*W.m*W.X:=by
   calc
    (W.bH.card:ℝ)*(T+W.e4*W.L)<=
      (δ*W.X)*(D*W.L):=
     mul_le_mul hanchor hTU hTU_nonneg
      (mul_nonneg hδ.le (Nat.cast_nonneg _))
    _=(δ*D)*W.X*W.L:=by ring
    _<=(aC.cd/8)*W.X*W.L:=by
     gcongr
    _<=(1/8:ℝ)*W.m*W.X:=by
     have hfloorLe:aC.cd*(W.L:ℝ)<=W.m:=
      hfloorLower.le
     calc
      (aC.cd/8)*W.X*W.L=
        ((1/8:ℝ)*W.X)*(aC.cd*W.L):=by ring
      _<=((1/8:ℝ)*W.X)*W.m:=
       mul_le_mul_of_nonneg_left hfloorLe (by positivity)
      _=(1/8:ℝ)*W.m*W.X:=by ring
  have hterm:∀ k∈W.bH,
    ((W.a5 k:ℕ):ℝ)-T-W.e4*W.L<=
     W.a2 (k,T):=by
   intro k hk
   unfold aa.a2
   exact le_max_left _ _
  have hsumTerm:=Finset.sum_le_sum hterm
  have hsumExpand:
    (∑ k∈W.bH,
      (((W.a5 k:ℕ):ℝ)-T-W.e4*W.L))=
     ((∑ k∈W.bH,W.a5 k:ℕ):ℝ)-
      (W.bH.card:ℝ)*(T+W.e4*W.L):=by
   push_cast
   simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
   ring
  rw [hsumExpand] at hsumTerm
  linarith
 have hA:0<=(1/2:ℝ)*W.m*W.X:=by positivity
 have hmass:=h9 W
  ((1/2:ℝ)*W.m*W.X) hA hpointwise
 simpa using hmass
theorem d5 (W:aa) (Z0:ℕ):
  W.ce Z0⊆W.dB:=by
 exact inter_subset_left
def dK (W:aa) (Z0:ℕ):ℝ:=
 eP W (W.ce Z0) (d5 W Z0)
theorem j1 (W:aa):
  aS W.dB=
   (W.bH.card:ℝ≥0∞)*ENNReal.ofReal (aK W):=by
 rw [aa.gi,aS]
 have hprod:
   (Measure.count.prod volume)
     (Set.prod (W.bH:Set ℕ) W.bZ)=
    Measure.count (W.bH:Set ℕ)*volume W.bZ:=
  MeasureTheory.Measure.prod_prod _ _
 rw [hprod]
 simp only [Measure.count_apply_finset,aa.bZ,
  ea,Real.volume_Icc,aK]
 congr 2
 ring
theorem nX (W:aa) (Z0:ℕ) (cstar:ℝ)
  (hcstar:0<=cstar)
  (hsparse:(cs W.ar.S W.X:ℝ)<=cstar*W.X):
  dK W Z0<=
   Z0*cstar*W.m*W.X*aK W:=by
 have _hcstar:0<=cstar:=hcstar
 have hc:(0:ℝ)<=((W.m*Z0:ℕ):ℝ):=Nat.cast_nonneg _
 have hlength:0<=aK W:=by
  exact mul_nonneg W.af.la.le (Nat.cast_nonneg _)
 have hmass:
   gN (W.ce Z0) W.a2<=
    ENNReal.ofReal (((W.m*Z0:ℕ):ℝ))*
     aS W.dB:=by
  unfold gN
  calc
   (∫⁻ e in W.ce Z0,ENNReal.ofReal (W.a2 e)
     ∂aS)<=
     ∫⁻ _e in W.ce Z0,
      ENNReal.ofReal (((W.m*Z0:ℕ):ℝ))
       ∂aS:=by
    apply setLIntegral_mono measurable_const
    intro e he
    apply ENNReal.ofReal_le_ofReal
    exact_mod_cast he.2
   _<=∫⁻ _e in W.dB,
      ENNReal.ofReal (((W.m*Z0:ℕ):ℝ))
       ∂aS:=
    lintegral_mono_set (d5 W Z0)
   _=ENNReal.ofReal (((W.m*Z0:ℕ):ℝ))*
      aS W.dB:=
    setLIntegral_const _ _
 have hleft_top:gN (W.ce Z0) W.a2≠⊤:=
  (eG W (W.ce Z0)
   (d5 W Z0)).n5
 have hright_top:
   ENNReal.ofReal (((W.m*Z0:ℕ):ℝ))*
     aS W.dB≠⊤:=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
   (fs W)
 have hto:=(ENNReal.toReal_le_toReal hleft_top hright_top).2 hmass
 have hreal:dK W Z0<=
   (((W.m*Z0:ℕ):ℝ))*W.bH.card*aK W:=by
  change (gN (W.ce Z0) W.a2).toReal<=_
  rw [j1] at hto
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,
   ENNReal.toReal_natCast,ENNReal.toReal_ofReal hlength,mul_assoc] using hto
 have hanchors:(W.bH.card:ℝ)<=cstar*W.X:=by
  calc
   (W.bH.card:ℝ)<=cs W.ar.S W.X:=by
    exact_mod_cast gb W
   _<=cstar*W.X:=hsparse
 calc
  dK W Z0<=
    (((W.m*Z0:ℕ):ℝ))*W.bH.card*aK W:=hreal
  _<=(((W.m*Z0:ℕ):ℝ))*
    (cstar*W.X)*aK W:=by
   gcongr
  _=Z0*cstar*W.m*W.X*aK W:=by
   push_cast
   ring
end Erdos260
noncomputable section
open Filter MeasureTheory Set Topology Asymptotics
open scoped BigOperators ENNReal
namespace Erdos260
structure ac where
 A:ℤ
 C:ℤ
 H:ℤ
 K:ℤ
 gD:0< H
namespace ac
def aL (Q:ℕ) (line:ac):ℚ:=
 (line.K:ℚ)/((Q:ℚ)*line.H)
def ay (Q g:ℕ) (line:ac):ac where
 A:=line.A+g
 C:=(2:ℤ)^g*line.C-(Q:ℤ)*(line.A+g)
 H:=line.H
 K:=(2:ℤ)^g*line.K-(Q:ℤ)*line.H
 gD:=line.gD
def ah (Q:ℕ):ac->al->ac
 | line,[]=> line
 | line,g::gs=> ah Q (line.ay Q g) gs
def aH (line:ac):ℤ:=
 line.H*line.C-line.K*line.A
def dm (line:ac) (x r:ℤ):Prop:=
 ∃ t:ℤ,x=line.A+line.H*t/\r=line.C+line.K*t
def l6 (line:ac):ℕ:=
 line.H.natAbs/Int.gcd line.H line.K
end ac
structure cV where
 H:ℕ
 K:ℤ
 mj:ℤ
 gD:0< H
 m0:Nat.gcd H K.natAbs=1
namespace cV
def dm (line:cV) (x r:ℤ):Prop:=
 (line.H:ℤ)*r-line.K*x=line.mj
def aL (Q:ℕ) (line:cV):ℚ:=
 (line.K:ℚ)/((Q:ℚ)*line.H)
end cV
def n3 (line:ac) (geometric:cV):Prop:=
 ∀ x r:ℤ,line.dm x r↔geometric.dm x r
namespace ac
def bu (line:ac):ℕ:=
 Int.gcd line.H line.K
theorem eQ (line:ac):0< line.bu:=by
 exact Int.gcd_pos_of_ne_zero_left line.K (ne_of_gt line.gD)
def a3 (line:ac):ℤ:=
 line.H/(line.bu:ℤ)
def co (line:ac):ℤ:=
 line.K/(line.bu:ℤ)
theorem ee (line:ac):
  0< line.a3:=by
 have hd:(0:ℤ)< line.bu:=by
  exact_mod_cast line.eQ
 have hfactor:
   line.a3*(line.bu:ℤ)=line.H:=by
  exact Int.ediv_mul_cancel (Int.gcd_dvd_left line.H line.K)
 nlinarith [line.gD]
def nD (line:ac) (t:ℤ):ac where
 A:=line.A+line.H*t
 C:=line.C+line.K*t
 H:=line.H
 K:=line.K
 gD:=line.gD
def aq (line:ac):cV where
 H:=line.a3.natAbs
 K:=line.co
 mj:=line.aH/(line.bu:ℤ)
 gD:=Int.natAbs_pos.mpr (ne_of_gt line.ee)
 m0:=by
  change Int.gcd
   (line.H/(line.bu:ℤ))
   (line.K/(line.bu:ℤ))=1
  exact Int.gcd_div_gcd_div_gcd line.eQ
theorem c5 (line:ac):
  (line.aq.H:ℤ)=line.a3:=by
 simp [aq,abs_of_pos line.ee]
theorem mX (line:ac) (t:ℤ):
  (line.nD t).aq=line.aq:=by
 unfold aq nD a3 co
  bu aH
 congr 1
 ring_nf
theorem c7 (line:ac) (x r:ℤ)
  (h:line.dm x r):line.aq.dm x r:=by
 rcases h with ⟨t,rfl,rfl⟩
 rw [cV.dm,c5]
 have hHfactor:
   line.a3*(line.bu:ℤ)=line.H:=by
  exact Int.ediv_mul_cancel (Int.gcd_dvd_left line.H line.K)
 have hKfactor:
   line.co*(line.bu:ℤ)=line.K:=by
  exact Int.ediv_mul_cancel (Int.gcd_dvd_right line.H line.K)
 have hdvdIntercept:
   (line.bu:ℤ) ∣ line.aH:=by
  refine ⟨line.a3*line.C-
   line.co*line.A,?_⟩
  simp only [aH]
  rw [←hHfactor,←hKfactor]
  ring
 have hdne:(line.bu:ℤ)≠0:=by
  exact_mod_cast (ne_of_gt line.eQ)
 change
  line.a3*(line.C+line.K*t)-
    line.co*(line.A+line.H*t)=
   line.aH/(line.bu:ℤ)
 apply mul_right_cancel₀ hdne
 rw [Int.ediv_mul_cancel hdvdIntercept]
 simp only [←hHfactor,←hKfactor,aH]
 ring
end ac
namespace cV
theorem ma
  (u v:cV) (x₁ r₁ x₂ r₂:ℤ) (hx:x₁≠x₂)
  (hu₁:u.dm x₁ r₁) (hu₂:u.dm x₂ r₂)
  (hv₁:v.dm x₁ r₁) (hv₂:v.dm x₂ r₂):u=v:=by
 have huDet:(u.H:ℤ)*(r₂-r₁)=u.K*(x₂-x₁):=by
  rw [cV.dm] at hu₁ hu₂
  linarith
 have hvDet:(v.H:ℤ)*(r₂-r₁)=v.K*(x₂-x₁):=by
  rw [cV.dm] at hv₁ hv₂
  linarith
 have hdx:x₂-x₁≠0:=sub_ne_zero.mpr (Ne.symm hx)
 have hcross:u.K*(v.H:ℤ)=v.K*(u.H:ℤ):=by
  apply mul_right_cancel₀ hdx
  calc
   (u.K*(v.H:ℤ))*(x₂-x₁)=
     (v.H:ℤ)*(u.K*(x₂-x₁)):=by ring
   _=(v.H:ℤ)*((u.H:ℤ)*(r₂-r₁)):=by rw [←huDet]
   _=(u.H:ℤ)*((v.H:ℤ)*(r₂-r₁)):=by ring
   _=(u.H:ℤ)*(v.K*(x₂-x₁)):=by rw [hvDet]
   _=(v.K*(u.H:ℤ))*(x₂-x₁):=by ring
 have habs:u.K.natAbs*v.H=v.K.natAbs*u.H:=by
  have:=congrArg Int.natAbs hcross
  simpa [Int.natAbs_mul] using this
 have huCop:Nat.Coprime u.H u.K.natAbs:=u.m0
 have hvCop:Nat.Coprime v.H v.K.natAbs:=v.m0
 have huDvdMul:u.H ∣ u.K.natAbs*v.H:=by
  refine ⟨v.K.natAbs,?_⟩
  calc
   u.K.natAbs*v.H=v.K.natAbs*u.H:=habs
   _=u.H*v.K.natAbs:=Nat.mul_comm _ _
 have hvDvdMul:v.H ∣ v.K.natAbs*u.H:=by
  refine ⟨u.K.natAbs,?_⟩
  calc
   v.K.natAbs*u.H=u.K.natAbs*v.H:=habs.symm
   _=v.H*u.K.natAbs:=Nat.mul_comm _ _
 have huDvd:u.H ∣ v.H:=(huCop.dvd_mul_left).mp huDvdMul
 have hvDvd:v.H ∣ u.H:=(hvCop.dvd_mul_left).mp hvDvdMul
 have hH:u.H=v.H:=Nat.dvd_antisymm huDvd hvDvd
 have hK:u.K=v.K:=by
  rw [hH] at hcross
  exact mul_right_cancel₀ (by exact_mod_cast v.gD.ne') hcross
 have hintercept:u.mj=v.mj:=by
  rw [cV.dm] at hu₁ hv₁
  rw [hH,hK] at hu₁
  linarith
 cases u
 cases v
 simp_all
end cV
inductive bJ
 | interior
 | boundaryZero
 | boundaryOne
 | exterior
 deriving DecidableEq,Repr
def ao (μ:ℚ):bJ:=
 if μ=0 then .boundaryZero
 else if μ=1 then .boundaryOne
 else if 0< μ/\μ< 1 then .interior
 else .exterior
inductive aZ (Q:ℕ):ac->al->ac->Prop
 | nil (line:ac):aZ Q line [] line
 | cons (line next cE:ac) (g:ℕ) (gs:al)
   (hnext:next=line.ay Q g)
   (c9:aZ Q next gs cE):
   aZ Q line (g::gs) cE
theorem ac.cO (Q:ℕ) (line:ac)
  (u v:al):
  line.ah Q (u++v)=
   (line.ah Q u).ah Q v:=by
 induction u generalizing line with
 | nil=> rfl
 | cons g gs ih=>
   simp only [List.cons_append,ac.ah]
   exact ih (line.ay Q g)
theorem ac.bE (Q:ℕ) (hQ:0< Q)
  (line:ac) (g:ℕ):
  (line.ay Q g).aL Q=
   (2:ℚ)^g*line.aL Q-1:=by
 have hQ0:(Q:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt hQ)
 have hH0:(line.H:ℚ)≠0:=by
  exact_mod_cast (ne_of_gt line.gD)
 simp only [ac.aL,ac.ay]
 push_cast
 field_simp [hQ0,hH0]
theorem ac.iw (Q g:ℕ) (hQ:0< Q)
  (line:ac):
  ((line.ay Q g).aL Q:ℝ)=
   (2:ℝ)^g*(line.aL Q:ℝ)-1:=by
 exact_mod_cast ac.bE Q hQ line g
theorem ac.iY (Q:ℕ) (hQ:0< Q)
  (line:ac) (aU:al):
  ((line.ah Q aU).aL Q:ℝ)=
   e6 aU (line.aL Q:ℝ):=by
 induction aU generalizing line with
 | nil=> rfl
 | cons g gs ih=>
   simp only [ac.ah,e6]
   rw [ih,ac.iw Q g hQ line]
theorem ac.cC (Q:ℕ) (hQ:0< Q)
  (left right:ac) (aU:al)
  (hslope:left.aL Q=right.aL Q):
  (left.ah Q aU).aL Q=
   (right.ah Q aU).aL Q:=by
 induction aU generalizing left right with
 | nil=> exact hslope
 | cons g gs ih=>
   simp only [ac.ah]
   apply ih
   rw [ac.bE Q hQ,
    ac.bE Q hQ,hslope]
theorem aP (Q:ℕ) (line:ac)
  (bz:al) (cE:ac):
  aZ Q line bz cE↔
   cE=line.ah Q bz:=by
 constructor
 ·intro h
  induction h with
  | nil=> rfl
  | cons line next cE g gs hnext c9 ih=>
    subst next
    exact ih
 ·intro h
  subst cE
  induction bz generalizing line with
  | nil=> exact aZ.nil line
  | cons g gs ih=>
    exact aZ.cons line (line.ay Q g)
     ((line.ay Q g).ah Q gs) g gs rfl
     (ih (line.ay Q g))
theorem fp (μ:ℚ):
  ao μ=.exterior↔μ< 0\/1< μ:=by
 constructor
 ·intro h
  by_cases hneg:μ< 0
  ·exact Or.inl hneg
  by_cases hgt:1< μ
  ·exact Or.inr hgt
  exfalso
  have hnonneg:0<=μ:=le_of_not_gt hneg
  have hle:μ<=1:=le_of_not_gt hgt
  by_cases h0:μ=0
  ·subst μ
   simp [ao] at h
  by_cases h1:μ=1
  ·subst μ
   simp [ao] at h
  have hi:0< μ/\μ< 1:=
   ⟨lt_of_le_of_ne hnonneg (Ne.symm h0),lt_of_le_of_ne hle h1⟩
  simp [ao,h0,h1,hi] at h
 ·rintro (hneg | hgt)
  ·have h0:μ≠0:=ne_of_lt hneg
   have h1:μ≠1:=by linarith
   have hi:¬ (0< μ/\μ< 1):=by
    rintro ⟨hpos,_⟩
    linarith
   simp [ao,h0,h1,hi]
  ·have h0:μ≠0:=by linarith
   have h1:μ≠1:=ne_of_gt hgt
   have hi:¬ (0< μ/\μ< 1):=by
    rintro ⟨_,hlt⟩
    linarith
   simp [ao,h0,h1,hi]
theorem jE (Q g:ℕ) (hQ:0< Q)
  (hg:1<=g) (line:ac)
  (hline:ao (line.aL Q)=.exterior):
  ao ((line.ay Q g).aL Q)=.exterior:=by
 rw [ac.bE Q hQ]
 rw [fp] at hline ⊢
 rcases hline with hneg | hgt
 ·left
  have hpow:(0:ℚ)< (2:ℚ)^g:=by positivity
  nlinarith [mul_neg_of_pos_of_neg hpow hneg]
 ·right
  have hpow:(2:ℚ)<=(2:ℚ)^g:=by
   simpa using (pow_le_pow_right₀ (by norm_num:(1:ℚ)<=2) hg)
  nlinarith [mul_le_mul_of_nonneg_left hgt.le (by positivity:(0:ℚ)<=2^g)]
theorem iP (Q:ℕ) (hQ:0< Q)
  (line:ac) (aU:al) (dd:aU.cb)
  (hline:ao (line.aL Q)=.exterior):
  ao ((line.ah Q aU).aL Q)=.exterior:=by
 induction aU generalizing line with
 | nil=> simpa only [ac.ah] using hline
 | cons g gs ih=>
   have hg:1<=g:=dd g (by simp)
   have hgs:al.cb gs:=by
    intro x hx
    exact dd x (by simp [hx])
   exact ih (line.ay Q g) hgs
    (jE Q g hQ hg line hline)
def aO (Q:ℕ) (line:ac) (bz:al):Prop:=
 ∀ r ≤ bz.length,∃ state:ac,
  aZ Q line (bz.take r) state/\
   ao (state.aL Q)=.interior
def dT (Q:ℕ) (line:ac) (bz:al):Prop:=
 ao (line.aL Q)=.exterior/\
  ∀ r ≤ bz.length,∃ state:ac,
   aZ Q line (bz.take r) state/\
    ao (state.aL Q)=.exterior
theorem eT (Q:ℕ) (hQ:0< Q)
  (line:ac) (aU:al) (dd:aU.cb)
  (hline:ao (line.aL Q)=.exterior):
  dT Q line aU:=by
 refine ⟨hline,?_⟩
 intro r hr
 refine ⟨line.ah Q (aU.take r),?_,?_⟩
 ·exact (aP Q line _ _).2 rfl
 ·apply iP Q hQ line (aU.take r)
  ·intro g hg
   exact dd g (List.mem_of_mem_take hg)
  ·exact hline
def ak (W:aa) (k:ℕ):al:=
 (W.aI k).bQ
  (Nat.floor (W.af.iv*W.L))
def bv (W:aa) (Z0:ℕ):Finset ℕ:=
 by
  classical
  exact W.bH.filter fun k=>
   ∃ T:ℝ,T∈W.bZ/\W.m*Z0< W.a2 (k,T)
def bf (W:aa) (Z0:ℕ):Finset al:=
 (bv W Z0).image (ak W)
def eF (W:aa) (Z0:ℕ) (p:al):ℕ:=
 ((bv W Z0).filter fun k=> ak W k=p).card
def aD (W:aa):ℝ:=
 Real.rpow W.X (1/2+W.af.rho)
def cf (W:aa) (Z0:ℕ) (p:al):Prop:=
 aD W<=eF W Z0 p
def fU (W:aa) (Z0:ℕ) (p:al):Prop:=
 (eF W Z0 p:ℝ)< aD W
def bs (W:aa) (Z0:ℕ):Set az:=
 W.dO Z0∩{e | fU W Z0 (ak W e.1)}
theorem eu (W:aa) (Z0:ℕ):
  bs W Z0⊆W.dB:=by
 intro e he
 exact he.1.1
def cv (W:aa) (Z0:ℕ):ℝ:=
 eP W (bs W Z0)
  (eu W Z0)
def di (W:aa) (Z0:ℕ):Finset ℕ:=
 by
  classical
  exact (bv W Z0).filter fun k=>
   fU W Z0 (ak W k)
theorem iU (W:aa) (Z0:ℕ):
  bs W Z0⊆
   Set.prod (di W Z0:Set ℕ) W.bZ:=by
 classical
 intro e he
 refine ⟨?_,he.1.1.2⟩
 rw [Finset.mem_coe,di,Finset.mem_filter]
 constructor
 ·rw [bv,Finset.mem_filter]
  refine ⟨he.1.1.1,e.2,he.1.1.2,?_⟩
  exact he.1.2
 ·exact he.2
theorem mQ (W:aa) (Z0:ℕ):
  ((di W Z0).card:ℝ)<=
   ((bf W Z0).card:ℝ)*aD W:=by
 classical
 let rarePrefixes:Finset al:=
  (bf W Z0).filter fun p=> fU W Z0 p
 let fibres:al->Finset ℕ:=fun p=>
  (bv W Z0).filter fun k=> ak W k=p
 have hsubset:di W Z0⊆rarePrefixes.biUnion fibres:=by
  intro k hk
  rw [di,Finset.mem_filter] at hk
  rw [Finset.mem_biUnion]
  refine ⟨ak W k,?_,?_⟩
  ·change ak W k∈
    (bf W Z0).filter fun p=> fU W Z0 p
   rw [Finset.mem_filter]
   constructor
   ·rw [bf,Finset.mem_image]
    exact ⟨k,hk.1,rfl⟩
   ·exact hk.2
  ·change k∈(bv W Z0).filter fun j=>
    ak W j=ak W k
   rw [Finset.mem_filter]
   exact ⟨hk.1,rfl⟩
 have hcardNat:(di W Z0).card<=
   ∑ p∈rarePrefixes,(fibres p).card:=
  (Finset.card_le_card hsubset).trans Finset.card_biUnion_le
 have hcardReal:((di W Z0).card:ℝ)<=
   ∑ p∈rarePrefixes,((fibres p).card:ℝ):=by
  exact_mod_cast hcardNat
 calc
  ((di W Z0).card:ℝ)<=
    ∑ p∈rarePrefixes,((fibres p).card:ℝ):=hcardReal
  _<=∑ _p∈rarePrefixes,aD W:=by
   apply Finset.sum_le_sum
   intro p hp
   have hp':p∈(bf W Z0).filter fun q=>
     fU W Z0 q:=hp
   rw [Finset.mem_filter] at hp'
   simpa only [fibres,eF] using hp'.2.le
  _=(rarePrefixes.card:ℝ)*aD W:=by simp
  _<=((bf W Z0).card:ℝ)*aD W:=by
   have hcard:rarePrefixes.card<=(bf W Z0).card:=by
    apply Finset.card_le_card
    intro p hp
    have hp':p∈(bf W Z0).filter fun q=>
      fU W Z0 q:=hp
    exact (Finset.mem_filter.mp hp').1
   apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
   unfold aD
   exact Real.rpow_nonneg (by exact_mod_cast Nat.zero_le W.X) _
private theorem fG
  (W:aa) (Z0:ℕ):
  aS
    (Set.prod (di W Z0:Set ℕ) W.bZ)=
   ((di W Z0).card:ℝ≥0∞)*
    ENNReal.ofReal (aK W):=by
 rw [aS]
 have hprod:
   (Measure.count.prod volume)
     (Set.prod (di W Z0:Set ℕ) W.bZ)=
    Measure.count (di W Z0:Set ℕ)*volume W.bZ:=
  MeasureTheory.Measure.prod_prod _ _
 rw [hprod]
 simp only [Measure.count_apply_finset,aa.bZ,
  ea,Real.volume_Icc,aK]
 congr 2
 ring
private theorem mw (W:aa) (Z0:ℕ) (M:ℝ)
  (hM:0<=M)
  (hbound:∀ e∈bs W Z0,W.a2 e<=M):
  cv W Z0<=
   M*(di W Z0).card*aK W:=by
 have hmass:gN (bs W Z0) W.a2<=
   ENNReal.ofReal M*aS
    (Set.prod (di W Z0:Set ℕ) W.bZ):=by
  unfold gN
  calc
   (∫⁻ e in bs W Z0,ENNReal.ofReal (W.a2 e)
     ∂aS)<=
     ∫⁻ _e in bs W Z0,ENNReal.ofReal M
      ∂aS:=by
    apply setLIntegral_mono measurable_const
    intro e he
    exact ENNReal.ofReal_le_ofReal (hbound e he)
   _<=∫⁻ _e in Set.prod (di W Z0:Set ℕ) W.bZ,
     ENNReal.ofReal M ∂aS:=
    lintegral_mono_set (iU W Z0)
   _=ENNReal.ofReal M*aS
     (Set.prod (di W Z0:Set ℕ) W.bZ):=
    setLIntegral_const _ _
 have hleftTop:gN (bs W Z0) W.a2≠⊤:=
  (eG W (bs W Z0)
   (eu W Z0)).n5
 have hlength:0<=aK W:=
  mul_nonneg W.af.la.le (Nat.cast_nonneg _)
 have hrightTop:
   ENNReal.ofReal M*aS
     (Set.prod (di W Z0:Set ℕ) W.bZ)≠⊤:=by
  rw [fG]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
   (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
 have hto:=(ENNReal.toReal_le_toReal hleftTop hrightTop).2 hmass
 change (gN (bs W Z0) W.a2).toReal<=_
 rw [fG] at hto
 simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hM,
  ENNReal.toReal_natCast,ENNReal.toReal_ofReal hlength,mul_assoc] using hto
def cD (W:aa) (Z0:ℕ) (p:al)
  (line:ac):Prop:=
 ∀ k,k∈bv W Z0->ak W k=p->
  line.dm
   (W.ag.a (k-W.s)+p.span:ℤ)
   (bF W.ar (W.ag.a (k-W.s)+p.span))
private theorem dS (W:aa) (Z0 k:ℕ)
  (hk:k∈bv W Z0):W.s<=k:=by
 classical
 rw [bv,Finset.mem_filter] at hk
 rcases hk.2 with ⟨T,hT,hlarge⟩
 by_contra hnot
 have hspan:W.a5 k=0:=by
  simp [aa.a5,hnot]
 have hTnonneg:0<=T:=le_trans (by positivity) hT.1
 have hexcess:W.a2 (k,T)=0:=by
  rw [aa.a2,hspan]
  simp only [Nat.cast_zero,zero_sub]
  rw [max_eq_right]
  have heps:0<=W.e4*W.L:=
   mul_nonneg W.f5 (by positivity)
  linarith
 rw [hexcess] at hlarge
 have hnonneg:(0:ℝ)<=W.m*Z0:=by positivity
 linarith
theorem fb
  (W:aa) (Z0:ℕ) (p:al)
  (hcutoff:1< aD W)
  (hfrequent:cf W Z0 p)
  (u v:ac)
  (hu:cD W Z0 p u)
  (hv:cD W Z0 p v):
  u.aq=v.aq:=by
 classical
 let fibre:=(bv W Z0).filter fun k=> ak W k=p
 have hcardReal:(1:ℝ)< (fibre.card:ℝ):=
  lt_of_lt_of_le hcutoff hfrequent
 have hcard:1< fibre.card:=by exact_mod_cast hcardReal
 obtain ⟨k₁,hk₁,k₂,hk₂,hkne⟩:=Finset.one_lt_card.mp hcard
 have hk₁':=Finset.mem_filter.mp hk₁
 have hk₂':=Finset.mem_filter.mp hk₂
 let x₁:ℤ:=W.ag.a (k₁-W.s)+p.span
 let x₂:ℤ:=W.ag.a (k₂-W.s)+p.span
 let r₁:ℤ:=bF W.ar
  (W.ag.a (k₁-W.s)+p.span)
 let r₂:ℤ:=bF W.ar
  (W.ag.a (k₂-W.s)+p.span)
 have hs₁:=dS W Z0 k₁ hk₁'.1
 have hs₂:=dS W Z0 k₂ hk₂'.1
 have hind:k₁-W.s≠k₂-W.s:=by omega
 have hx:x₁≠x₂:=by
  intro heq
  have henum:W.ag.a (k₁-W.s)=
    W.ag.a (k₂-W.s):=by
   have hsumInt:
     (W.ag.a (k₁-W.s):ℤ)+p.span=
      W.ag.a (k₂-W.s)+p.span:=by
    simpa only [x₁,x₂] using heq
   have hsumNat:W.ag.a (k₁-W.s)+p.span=
     W.ag.a (k₂-W.s)+p.span:=by
    exact_mod_cast hsumInt
   exact Nat.add_right_cancel hsumNat
  exact hind (W.ag.b8.injective henum)
 have hu₁:u.dm x₁ r₁:=hu k₁ hk₁'.1 hk₁'.2
 have hu₂:u.dm x₂ r₂:=hu k₂ hk₂'.1 hk₂'.2
 have hv₁:v.dm x₁ r₁:=hv k₁ hk₁'.1 hk₁'.2
 have hv₂:v.dm x₂ r₂:=hv k₂ hk₂'.1 hk₂'.2
 apply cV.ma
  u.aq v.aq x₁ r₁ x₂ r₂ hx
 ·exact u.c7 x₁ r₁ hu₁
 ·exact u.c7 x₂ r₂ hu₂
 ·exact v.c7 x₁ r₁ hv₁
 ·exact v.c7 x₂ r₂ hv₂
def aE (W:aa) (k:ℕ):al:=
 (W.aI k).drop (ak W k).length
theorem iG (W:aa) (k:ℕ):
  (W.aI k).cb:=by
 unfold aa.aI
 split
 next hk=>
  change ∀ g,g∈
   (List.range (W.s+1)).map
    (fun j=> a8 W.ag (k-W.s+j))->0< g
  intro g hg
  obtain ⟨j,_hj,rfl⟩:=List.mem_map.mp hg
  exact (cX W.ag (k-W.s+j)).1
 next=> simp [al.cb]
theorem ed (W:aa) (k:ℕ):
  (W.aI k).length<=W.m:=by
 unfold aa.aI
 split
 next hk=> simp [aa.ly,d8,aa.m]
 next=> simp [aa.m]
theorem dM (W:aa) (k:ℕ):
  (aE W k).cb:=by
 intro g hg
 exact iG W k g (List.mem_of_mem_drop hg)
theorem dz (W:aa) (k:ℕ):
  (aE W k).length<=W.m:=by
 rw [aE,List.length_drop]
 exact (Nat.sub_le _ _).trans (ed W k)
theorem gt
  (W:aa) (k:ℕ):
  ak W k++aE W k=
   W.aI k:=by
 let w:=W.aI k
 let p:=ak W k
 obtain ⟨tail,c9⟩:=al.bX
  (W.aI k) (Nat.floor (W.af.iv*W.L))
 have hpw:p++tail=w:=by
  simpa [p,w,ak] using c9
 change p++w.drop p.length=w
 have htake:w.take p.length=p:=by
  rw [←hpw]
  simp
 simpa only [htake] using List.take_append_drop p.length w
theorem lw (W:aa) (k:ℕ):
  (W.aI k).span=
   (ak W k).span+(aE W k).span:=by
 rw [←gt W k]
 exact List.sum_append
def cJ (W:aa) (Z0:ℕ)
  (e:az) (line:ac) (bz:al):Prop:=
 cD W Z0 (ak W e.1) line/\
  bz.IsPrefix (aE W e.1)/\
  ∃ cE:ac,
   aZ W.ar.eta.den line bz cE
def n4 (W:aa) (Z0:ℕ)
  (e:az) (line:ac) (bz:al):Prop:=
 ∃ base cE:ac,∃ aJ fj:al,
  cD W Z0 (ak W e.1) base/\
   aE W e.1=aJ++bz++fj/\
   aZ W.ar.eta.den base aJ line/\
   aZ W.ar.eta.den line bz cE
def cK (W:aa) (Z0:ℕ)
  (e:az) (line:ac) (bz:al):Prop:=
 ∃ base cE:ac,∃ aJ fj:al,
  cD W Z0 (ak W e.1) base/\
   aE W e.1=aJ++bz++fj/\
   aZ W.ar.eta.den base aJ line/\
   (∀ r< aJ.length,∀ state:ac,
    aZ W.ar.eta.den base (aJ.take r) state->
     ao (state.aL W.ar.eta.den)≠.exterior)/\
   ao (line.aL W.ar.eta.den)=.exterior/\
   aZ W.ar.eta.den line bz cE
def bC (W:aa) (Z0:ℕ) (e:az):Prop:=
 e∈W.dO Z0/\cf W Z0 (ak W e.1)/\
  ∃ line:ac,∃ bz:al,
   cJ W Z0 e line bz/\
   aO W.ar.eta.den line bz/\
   W.a2 e/8<=bz.span
def ct (W:aa) (Z0:ℕ) (e:az):Prop:=
 e∈W.dO Z0/\cf W Z0 (ak W e.1)/\
  ¬ bC W Z0 e/\
  ∃ line:ac,∃ bz:al,
   cK W Z0 e line bz/\
   dT W.ar.eta.den line bz/\
   W.a2 e/4<=bz.span
def a1 (W:aa) (Z0:ℕ):Set az:=
 {e | bC W Z0 e}
def bS (W:aa) (Z0:ℕ):Set az:=
 {e | ct W Z0 e}
def aT (p:fV):ℝ:=
 (p.af.iv+1)*
  au (p.cd/(p.af.iv+1))
private def cr:al->List ℕ
 | []=> []
 | g::gs=> g::(cr gs).map (g+·)
@[simp] private theorem cumulativeSums_nil:cr []=[]:=rfl
@[simp] private theorem cumulativeSums_cons (g:ℕ) (gs:al):
  cr (g::gs)=g::(cr gs).map (g+·):=rfl
private theorem j0 (w:al):
  (cr w).length=w.length:=by
 induction w with
 | nil=> rfl
 | cons g gs ih=> simp [cr,ih]
private theorem jk {w:al}
  (hpos:∀ g∈w,0< g):
  ∀ x∈cr w,0< x:=by
 induction w with
 | nil=> simp
 | cons g gs ih=>
   have hg:0< g:=hpos g (by simp)
   have c9:∀ x∈gs,0< x:=by
    intro x hx
    exact hpos x (by simp [hx])
   intro x hx
   simp only [cumulativeSums_cons,List.mem_cons,List.mem_map] at hx
   rcases hx with rfl | ⟨y,hy,rfl⟩
   ·exact hg
   ·exact Nat.add_pos_right g (ih c9 y hy)
private theorem fA {w:al}
  (hpos:∀ g∈w,0< g):
  (cr w).Pairwise (·< ·):=by
 induction w with
 | nil=> simp
 | cons g gs ih=>
   have hg:0< g:=hpos g (by simp)
   have c9:∀ x∈gs,0< x:=by
    intro x hx
    exact hpos x (by simp [hx])
   rw [cumulativeSums_cons,List.pairwise_cons]
   constructor
   ·intro x hx
    rcases List.mem_map.mp hx with ⟨y,hy,rfl⟩
    have hypos:=jk c9 y hy
    omega
   ·rw [List.pairwise_map]
    exact (ih c9).imp (by intro a b hab;omega)
private theorem jG {w:al}
  (hpos:∀ g∈w,0< g):
  ∀ x∈cr w,x<=w.span:=by
 induction w with
 | nil=> simp
 | cons g gs ih=>
   have c9:∀ x∈gs,0< x:=by
    intro x hx
    exact hpos x (by simp [hx])
   intro x hx
   simp only [cumulativeSums_cons,List.mem_cons,List.mem_map] at hx
   rcases hx with rfl | ⟨y,hy,rfl⟩
   ·simp [al.span]
   ·have hy_le:y<=gs.sum:=by
     simpa only [al.span] using ih c9 y hy
    simp only [al.span,List.sum_cons]
    omega
private theorem lQ:Function.Injective cr:=by
 intro w
 induction w with
 | nil=>
   intro v hv
   cases v with
   | nil=> rfl
   | cons g gs=> simp at hv
 | cons g gs ih=>
   intro v hv
   cases v with
   | nil=> simp at hv
   | cons h hs=>
     simp only [cumulativeSums_cons] at hv
     have hgh:g=h:=(List.cons.inj hv).1
     subst h
     have c9:cr gs=cr hs:=by
      have hm:(cr gs).map (g+·)=
        (cr hs).map (g+·):=by
       exact List.cons.inj hv |>.2
      exact Function.Injective.list_map
       (fun _ _ hab=> Nat.add_left_cancel hab) hm
     exact congrArg (g::·) (ih c9)
private theorem lm {u v:List ℕ}
  (hu:u.Nodup) (hv:v.Nodup) (hset:u.toFinset=v.toFinset):
  u.Perm v:=by
 rw [List.perm_iff_count]
 intro x
 rw [hu.count,hv.count]
 have hmem:x∈u↔x∈v:=by
  rw [←List.mem_toFinset,←List.mem_toFinset,hset]
 simp only [hmem]
private theorem fc:
  Set.InjOn (fun w:al=> (cr w).toFinset)
   {w | ∀ g∈w,0< g}:=by
 intro u hu v hv henc
 have hpu:=fA hu
 have hpv:=fA hv
 have hperm:(cr u).Perm (cr v):=
  lm hpu.nodup hpv.nodup henc
 have heq:cr u=cr v:=
  hperm.eq_of_pairwise' hpu hpv
 exact lQ heq
theorem fu (words:Finset al)
  (H rMax:ℕ)
  (hpositive:∀ p∈words,∀ g∈p,0< g)
  (hspan:∀ p∈words,p.span<=H)
  (hlength:∀ p∈words,p.length<=rMax):
  words.card<=
   ∑ r∈Finset.Icc 0 rMax,
    H.choose r:=by
 classical
 let target:Finset (Finset ℕ):=
  (Finset.Icc 0 rMax).biUnion fun r=>
   Finset.powersetCard r (Finset.Icc 1 H)
 have hmaps:Set.MapsTo
   (fun w:al=> (cr w).toFinset)
   (words:Set al) (target:Set (Finset ℕ)):=by
  intro p hp
  have hcard:(cr p).toFinset.card=p.length:=by
   rw [List.toFinset_card_of_nodup (fA
    (hpositive p hp)).nodup,j0]
  have hsubset:(cr p).toFinset⊆Finset.Icc 1 H:=by
   intro x hx
   rw [List.mem_toFinset] at hx
   rw [Finset.mem_Icc]
   constructor
   ·exact jk (hpositive p hp) x hx
   ·exact (jG (hpositive p hp) x hx).trans (hspan p hp)
  simp only [Finset.mem_coe,target,Finset.mem_biUnion]
  refine ⟨p.length,?_,?_⟩
  ·exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,hlength p hp⟩
  ·exact Finset.mem_powersetCard.mpr ⟨hsubset,hcard⟩
 calc
  words.card<=target.card:=
   Finset.card_le_card_of_injOn _ hmaps
    (fc.mono (by
     intro p hp
     exact hpositive p hp))
  _<=∑ r∈Finset.Icc 0 rMax,
     (Finset.powersetCard r (Finset.Icc 1 H)).card:=
   Finset.card_biUnion_le
  _=∑ r∈Finset.Icc 0 rMax,H.choose r:=by
   apply Finset.sum_congr rfl
   intro r hr
   rw [Finset.card_powersetCard,Nat.card_Icc]
   congr 1
theorem jP (H rMax:ℕ):
  {w:al |
   (∀ g∈w,0< g)/\w.span<=H/\w.length<=rMax}.Finite:=by
 classical
 let E:Set al:=
  {w:al |
   (∀ g∈w,0< g)/\w.span<=H/\w.length<=rMax}
 let target:Finset (Finset ℕ):=
  (Finset.Icc 0 rMax).biUnion fun r=>
   Finset.powersetCard r (Finset.Icc 1 H)
 let encode:al->Finset ℕ:=
  fun w=> (cr w).toFinset
 have hmaps:Set.MapsTo encode E (target:Set (Finset ℕ)):=by
  intro w hw
  have hcard:(encode w).card=w.length:=by
   dsimp [encode]
   rw [List.toFinset_card_of_nodup (fA hw.1).nodup,
    j0]
  have hsubset:encode w⊆Finset.Icc 1 H:=by
   intro x hx
   dsimp [encode] at hx
   rw [List.mem_toFinset] at hx
   exact Finset.mem_Icc.mpr ⟨jk hw.1 x hx,
    (jG hw.1 x hx).trans hw.2.1⟩
  simp only [target,Finset.mem_coe,Finset.mem_biUnion]
  exact ⟨w.length,Finset.mem_Icc.mpr ⟨Nat.zero_le _,hw.2.2⟩,
   Finset.mem_powersetCard.mpr ⟨hsubset,hcard⟩⟩
 have himage:encode '' E⊆(target:Set (Finset ℕ)):=by
  rintro y ⟨w,hw,rfl⟩
  exact hmaps hw
 have hfiniteImage:(encode '' E).Finite:=target.finite_toSet.subset himage
 have hinj:Set.InjOn encode E:=by
  exact fc.mono (by
   intro w hw
   exact hw.1)
 simpa only [E] using Set.Finite.of_finite_image hfiniteImage hinj
theorem gY (H m:ℕ):
  (∑ r∈Finset.Icc 0 m,H.choose r)=
   ∑ q∈Finset.Icc 1 (m+1),H.choose (q-1):=by
 apply Finset.sum_bij (fun r _=> r+1)
 ·intro r hr
  simp only [Finset.mem_Icc] at hr ⊢
  omega
 ·intro r₁ hr₁ r₂ hr₂ h
  omega
 ·intro q hq
  simp only [Finset.mem_Icc] at hq
  refine ⟨q-1,?_,?_⟩
  ·simp only [Finset.mem_Icc]
   omega
  ·omega
 ·intro r hr
  simp
theorem dr (a c:ℝ)
  (ha:0< a) (hc:0<=c):
  Tendsto
   (fun L:ℕ=>
    (Nat.floor (a*(L:ℝ)+c):ℝ)/(L:ℝ))
   atTop (𝓝 a):=by
 have hlo:Tendsto
   (fun L:ℕ=> a+(c-1)/(L:ℝ)) atTop (𝓝 a):=by
  simpa using tendsto_const_nhds.add
   (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop:Tendsto (fun L:ℕ=> (L:ℝ)) atTop atTop))
 have hhi:Tendsto
   (fun L:ℕ=> a+c/(L:ℝ)) atTop (𝓝 a):=by
  simpa using tendsto_const_nhds.add
   (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop:Tendsto (fun L:ℕ=> (L:ℝ)) atTop atTop))
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
 ·filter_upwards [eventually_ge_atTop 1] with L hL
  have hLpos:(0:ℝ)< L:=by exact_mod_cast hL
  have hxlt:=Nat.lt_floor_add_one (a*(L:ℝ)+c)
  have hnum:a*(L:ℝ)+c-1<
    (Nat.floor (a*(L:ℝ)+c):ℝ):=by
   linarith
  have hdiv:=(div_lt_div_iff_of_pos_right hLpos).2 hnum
  have heq:a+(c-1)/(L:ℝ)=
    (a*(L:ℝ)+c-1)/(L:ℝ):=by
   field_simp
   ring
  rw [heq]
  exact hdiv.le
 ·filter_upwards [eventually_ge_atTop 1] with L hL
  have hLpos:(0:ℝ)< L:=by exact_mod_cast hL
  have hxnonneg:0<=a*(L:ℝ)+c:=by positivity
  have hnum:=Nat.floor_le hxnonneg
  have hdiv:=(div_le_div_iff_of_pos_right hLpos).2 hnum
  have heq:a+c/(L:ℝ)=
    (a*(L:ℝ)+c)/(L:ℝ):=by
   field_simp
  rw [heq]
  exact hdiv
theorem i0:Continuous au:=by
 rw [show au=fun x=> Real.binEntropy x/Real.log 2 by
  funext x
  rw [au,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog,Real.logb]
  field_simp
  ring]
 exact Real.binEntropy_continuous.div_const _
private def bg (ad:br) (CQ:ℝ) (L:ℕ):ℕ:=
 Nat.floor
  ((ad.af.iv+1)*(L:ℝ)+CQ)
private def bh (ad:br) (CQ:ℝ) (L:ℕ):ℝ:=
 ((Nat.floor (ad.aC.cd*(L:ℝ))+2:ℕ):ℝ)/
  ((bg ad CQ L+1:ℕ):ℝ)
private theorem nc:au (1/2:ℝ)=1:=by
 rw [au]
 have hhalf:(1/2:ℝ)=(2:ℝ)⁻¹:=by norm_num
 rw [show (1:ℝ)-1/2=1/2 by norm_num,hhalf]
 simp only [Real.logb,Real.log_inv]
 have hlog2:Real.log (2:ℝ)≠0:=ne_of_gt (Real.log_pos (by norm_num))
 field_simp
 ring
private theorem lp (ad:br)
  (CQ:ℝ) (hCQ:0<=CQ):
  Tendsto (bh ad CQ) atTop
   (𝓝 (ad.aC.cd/(ad.af.iv+1))):=by
 let A:ℝ:=ad.af.iv+1
 have hA:0< A:=by
  dsimp [A]
  linarith [ad.af.lf]
 have hnatTop:Tendsto (fun L:ℕ=> (L:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop
 have honeDiv:Tendsto (fun L:ℕ=> (1:ℝ)/(L:ℝ))
   atTop (𝓝 0):=tendsto_const_nhds.div_atTop hnatTop
 have hcapFloor:Tendsto
   (fun L:ℕ=>
    (bg ad CQ L:ℝ)/(L:ℝ))
   atTop (𝓝 A):=by
  simpa only [bg,A] using
   dr A CQ hA hCQ
 have hcap:Tendsto
   (fun L:ℕ=>
    ((bg ad CQ L+1:ℕ):ℝ)/(L:ℝ))
   atTop (𝓝 A):=by
  convert hcapFloor.add honeDiv using 1<;> simp [Nat.cast_add,add_div]
 have hkFloor:Tendsto
   (fun L:ℕ=>
    (Nat.floor (ad.aC.cd*(L:ℝ)):ℝ)/(L:ℝ))
   atTop (𝓝 ad.aC.cd):=by
  simpa using dr ad.aC.cd 0
   ad.aC.fr (le_refl 0)
 have htwoDiv:Tendsto (fun L:ℕ=> (2:ℝ)/(L:ℝ))
   atTop (𝓝 0):=tendsto_const_nhds.div_atTop hnatTop
 have hnum:Tendsto
   (fun L:ℕ=>
    ((Nat.floor (ad.aC.cd*(L:ℝ))+2:ℕ):ℝ)/
     (L:ℝ))
   atTop (𝓝 ad.aC.cd):=by
  convert hkFloor.add htwoDiv using 1<;> simp [Nat.cast_add,add_div]
 have hquot:=hnum.div hcap (ne_of_gt hA)
 apply hquot.congr'
 filter_upwards [eventually_ge_atTop 1] with L hL
 have hL0:(L:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hL)
 dsimp [bh]
 field_simp
private def e9 (ad:br) (CQ:ℝ) (L:ℕ):ℝ:=
 if L=0 then 0 else
  |(((bg ad CQ L+1:ℕ):ℝ)/(L:ℝ))*
     au (bh ad CQ L)-
    aT ad.aC|+
   2*Real.log (((bg ad CQ L+1:ℕ):ℝ))/
    ((L:ℝ)*Real.log 2)
private theorem j8 (ad:br)
  (CQ:ℝ) (hCQ:0<=CQ):
  Tendsto (e9 ad CQ) atTop (𝓝 0):=by
 let A:ℝ:=ad.af.iv+1
 have hA:0< A:=by
  dsimp [A]
  linarith [ad.af.lf]
 have hA0:A≠0:=ne_of_gt hA
 have hnatTop:Tendsto (fun L:ℕ=> (L:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop
 have honeDiv:Tendsto (fun L:ℕ=> (1:ℝ)/(L:ℝ))
   atTop (𝓝 0):=tendsto_const_nhds.div_atTop hnatTop
 have hcapFloor:Tendsto
   (fun L:ℕ=>
    (bg ad CQ L:ℝ)/(L:ℝ))
   atTop (𝓝 A):=by
  simpa only [bg,A] using
   dr A CQ hA hCQ
 have hcap:Tendsto
   (fun L:ℕ=>
    ((bg ad CQ L+1:ℕ):ℝ)/(L:ℝ))
   atTop (𝓝 A):=by
  convert hcapFloor.add honeDiv using 1<;> simp [Nat.cast_add,add_div]
 have hkFloor:Tendsto
   (fun L:ℕ=>
    (Nat.floor (ad.aC.cd*(L:ℝ)):ℝ)/(L:ℝ))
   atTop (𝓝 ad.aC.cd):=by
  simpa using dr ad.aC.cd 0
   ad.aC.fr (le_refl 0)
 have htwoDiv:Tendsto (fun L:ℕ=> (2:ℝ)/(L:ℝ))
   atTop (𝓝 0):=tendsto_const_nhds.div_atTop hnatTop
 have hnum:Tendsto
   (fun L:ℕ=>
    ((Nat.floor (ad.aC.cd*(L:ℝ))+2:ℕ):ℝ)/
     (L:ℝ))
   atTop (𝓝 ad.aC.cd):=by
  convert hkFloor.add htwoDiv using 1<;> simp [Nat.cast_add,add_div]
 have halpha:Tendsto (bh ad CQ) atTop
   (𝓝 (ad.aC.cd/A)):=by
  have hquot:=hnum.div hcap hA0
  apply hquot.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0:(L:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hL)
  dsimp [bh]
  field_simp
 have hentropy:Tendsto
   (fun L=> au (bh ad CQ L))
   atTop (𝓝 (au (ad.aC.cd/A))):=
  i0.continuousAt.tendsto.comp halpha
 have hmain:Tendsto
   (fun L:ℕ=>
    ((bg ad CQ L+1:ℕ):ℝ)/(L:ℝ)*
     au (bh ad CQ L))
   atTop (𝓝 (aT ad.aC)):=by
  have:=hcap.mul hentropy
  rw [aT,ad.c8]
  simpa only [A] using this
 have habs:Tendsto
   (fun L:ℕ=>
    |(((bg ad CQ L+1:ℕ):ℝ)/(L:ℝ))*
      au (bh ad CQ L)-
     aT ad.aC|)
   atTop (𝓝 0):=by
  have hconst:Tendsto
    (fun _:ℕ=> aT ad.aC)
    atTop (𝓝 (aT ad.aC)):=tendsto_const_nhds
  simpa using (hmain.sub hconst).abs
 have hxTop:Tendsto
   (fun L:ℕ=> A*(L:ℝ)+CQ) atTop atTop:=by
  have hmul:Tendsto (fun L:ℕ=> A*(L:ℝ)) atTop atTop:=
   Filter.Tendsto.const_mul_atTop hA hnatTop
  exact Filter.tendsto_atTop_mono
   (fun L=> le_add_of_nonneg_right hCQ) hmul
 have hcapNatTop:Tendsto
   (fun L:ℕ=> bg ad CQ L+1) atTop atTop:=by
  have hfloor:Tendsto
    (fun L:ℕ=> bg ad CQ L) atTop atTop:=by
   simpa only [bg,A,Function.comp_def] using
    tendsto_nat_floor_atTop.comp hxTop
  exact Filter.tendsto_atTop_mono (fun L=> Nat.le_succ _) hfloor
 have hcapRealTop:Tendsto
   (fun L:ℕ=> ((bg ad CQ L+1:ℕ):ℝ))
   atTop atTop:=hnatTop.comp hcapNatTop
 have hlogOverCap:Tendsto
   (fun L:ℕ=>
    Real.log (((bg ad CQ L+1:ℕ):ℝ))/
     (((bg ad CQ L+1:ℕ):ℝ)))
   atTop (𝓝 0):=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hcapRealTop
 have hlogOverL:Tendsto
   (fun L:ℕ=>
    Real.log (((bg ad CQ L+1:ℕ):ℝ))/
     (L:ℝ))
   atTop (𝓝 0):=by
  have hprod:=hlogOverCap.mul hcap
  have hprod':Tendsto
    (fun L:ℕ=>
     Real.log (((bg ad CQ L+1:ℕ):ℝ))/
       (((bg ad CQ L+1:ℕ):ℝ))*
      (((bg ad CQ L+1:ℕ):ℝ)/(L:ℝ)))
    atTop (𝓝 0):=by simpa using hprod
  apply hprod'.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0:(L:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hL)
  have hcapPos:(0:ℝ)<
    ((bg ad CQ L+1:ℕ):ℝ):=by positivity
  field_simp [hL0,ne_of_gt hcapPos]
 have hpoly:Tendsto
   (fun L:ℕ=>
    2*Real.log (((bg ad CQ L+1:ℕ):ℝ))/
     ((L:ℝ)*Real.log 2))
   atTop (𝓝 0):=by
  have hlog2:Real.log 2≠0:=ne_of_gt (Real.log_pos (by norm_num))
  have hsimple:Tendsto
    (fun L:ℕ=>
     (2*(Real.log (((bg ad CQ L+1:ℕ):ℝ))/
      (L:ℝ)))/Real.log 2)
    atTop (𝓝 0):=by
   simpa using (tendsto_const_nhds.mul hlogOverL).div_const (Real.log 2)
  apply hsimple.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0:(L:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hL)
  field_simp [hL0,hlog2]
 have hsum:Tendsto
   (fun L:ℕ=>
    |(((bg ad CQ L+1:ℕ):ℝ)/(L:ℝ))*
      au (bh ad CQ L)-
     aT ad.aC|+
    2*Real.log (((bg ad CQ L+1:ℕ):ℝ))/
     ((L:ℝ)*Real.log 2))
   atTop (𝓝 0):=by simpa using habs.add hpoly
 apply hsum.congr'
 filter_upwards [eventually_ge_atTop 1] with L hL
 simp only [e9,Nat.ne_of_gt hL,if_false]
private theorem iN (W:aa)
  (Z0 H:ℕ)
  (hspan:∀ p∈bf W Z0,p.span<=H):
  (bf W Z0).card<=
   ∑ r∈Finset.Icc 0 W.m,
    H.choose r:=by
 have hpositive:∀ p∈bf W Z0,∀ g∈p,0< g:=by
  intro p hp g hg
  rw [bf,Finset.mem_image] at hp
  rcases hp with ⟨k,hk,rfl⟩
  have hpref:=al.bX
   (W.aI k)
   (Nat.floor (W.af.iv*W.L))
  have hgraw:g∈W.aI k:=hpref.subset hg
  unfold aa.aI at hgraw
  split at hgraw
  next hsk=>
   simp only [aa.ly,d8,List.mem_map,
    List.mem_range] at hgraw
   rcases hgraw with ⟨j,hj,rfl⟩
   exact (cX W.ag _).1
  next hsk=> simp at hgraw
 have hlength:∀ p∈bf W Z0,p.length<=W.m:=by
  intro p hp
  rw [bf,Finset.mem_image] at hp
  rcases hp with ⟨k,hk,rfl⟩
  have hpref:=al.bX
   (W.aI k)
   (Nat.floor (W.af.iv*W.L))
  calc
   (ak W k).length<=(W.aI k).length:=
    List.IsPrefix.length_le hpref
   _<=W.m:=by
    unfold aa.aI
    split
    ·simp [aa.ly,d8,aa.m]
    ·exact Nat.zero_le _
 exact fu _ H W.m hpositive hspan hlength
theorem cR (ad:br)
  (gap:dF ad.Q) (F:db)
  (hF:F.cW ad):
  ∀ᶠ L:ℕ in atTop,∀ k:ℕ,k∈(F.aG L).bH->
   ∀ g∈(F.aG L).aI k,
    g<=L+gap.bR+1:=by
 let earlyBound:=
  (Finset.range gap.x0).sup fun i=> a8 F.ag i
 filter_upwards [eventually_ge_atTop earlyBound] with L hL
 intro k hk g hg
 have hkUpper:(F.aG L).ag.a k<=2*(F.aG L).X:=
  (Finset.mem_filter.mp hk).2.2
 unfold aa.aI at hg
 split at hg
 next hsk=>
  simp only [aa.ly,d8,List.mem_map,
   List.mem_range] at hg
  obtain ⟨j,hj,rfl⟩:=hg
  let i:=k-(F.aG L).s+j
  have hi_le_k:i<=k:=by
   dsimp [i]
   omega
  have hiIndex:i< F.ag.a i:=
   ds F.ag i
  have henum_i:(F.aG L).ag.a i=F.ag.a i:=
   F.jX L i
  have henum_k:(F.aG L).ag.a k=F.ag.a k:=
   F.jX L k
  have hsupportGap:
    a8 (F.aG L).ag i=a8 F.ag i:=by
   simp only [a8,F.jX]
  rw [hsupportGap]
  by_cases hearly:F.ag.a i< gap.x0
  ·have hiRange:i∈Finset.range gap.x0:=by
    simp only [Finset.mem_range]
    exact hiIndex.trans hearly
   have hgapEarly:a8 F.ag i<=earlyBound:=by
    exact Finset.le_sup (f:=fun t=> a8 F.ag t) hiRange
   omega
  ·have hx0:gap.x0<=F.ag.a i:=Nat.le_of_not_gt hearly
   have hden:F.ar.eta.den=ad.Q:=hF.1
   have hgap:=gap.bound F.ar hden (F.ag.a i) hx0
    (a8 F.ag i)
    (cX F.ag i)
   have hai_le_hak:F.ag.a i<=F.ag.a k:=
    F.ag.b8.monotone hi_le_k
   have hai_le_scale:F.ag.a i<=2*a4 L:=by
    calc
     F.ag.a i<=F.ag.a k:=hai_le_hak
     _=(F.aG L).ag.a k:=henum_k.symm
     _<=2*(F.aG L).X:=hkUpper
     _=2*a4 L:=by
      rw [aa.X,F.du]
   have hlog:Nat.log 2 (F.ag.a i)<=L+1:=by
    calc
     Nat.log 2 (F.ag.a i)<=
       Nat.log 2 (2*a4 L):=Nat.log_mono_right hai_le_scale
     _=L+1:=by
      rw [a4,show 2*2^L=2^(L+1) by
       rw [pow_succ]
       omega]
      exact Nat.log_pow Nat.one_lt_two (L+1)
   omega
 next hsk=> simp at hg
private theorem hl (W:aa) (k:ℕ):
  (W.aI k).span=W.a5 k:=by
 unfold aa.aI aa.a5
 split<;> rfl
theorem gd (ad:br):
  ∃ CQ:ℝ,0<=CQ/\∀ Z0:ℕ,
   Nat.ceil
     (2*ad.af.iv/ad.aC.cd)<=Z0->
   ∀ F:db,F.cW ad->
    ∀ᶠ L:ℕ in atTop,
     ∀ e:az,e∈(F.aG L).dO Z0->
      let p:=ak (F.aG L) e.1
      (F.aG L).af.iv*(F.aG L).L< p.span/\
       (p.span:ℝ)<=
        ((F.aG L).af.iv+1)*
          (F.aG L).L+CQ/\
       (F.aG L).a2 e/2<=
        (F.aG L).a5 e.1-p.span:=by
 obtain ⟨gap⟩:=fT ad.Q ad.kH
 let CQ:ℝ:=gap.bR+1
 refine ⟨CQ,by positivity,?_⟩
 intro Z0 hZ0 F hF
 filter_upwards [cR ad gap F hF,
  eventually_ge_atTop (gap.bR+2)] with L hgap hL
 intro e he
 dsimp only
 let p:=ak (F.aG L) e.1
 have hstruct:(F.aG L).af=ad.af:=
  (F.d9 L).trans hF.2.1
 have hpEq:p=
   ((F.aG L).aI e.1).bQ
    (Nat.floor (ad.af.iv*(L:ℝ))):=by
  dsimp [p,ak]
  rw [F.du,hstruct]
 have hs:(F.aG L).s=
   Nat.floor (ad.aC.cd*(L:ℝ)):=by
  rw [F.jY,hF.2.2.1]
 have hLposNat:0< L:=by omega
 have hLpos:(0:ℝ)< L:=by exact_mod_cast hLposNat
 have hCaffPos:0< ad.af.iv:=
  lt_trans (by norm_num) ad.af.lf
 have hcutReal:
   2*ad.af.iv/ad.aC.cd<=(Z0:ℝ):=by
  exact (Nat.le_ceil _).trans (by exact_mod_cast hZ0)
 have hcoeff:
   2*ad.af.iv<=ad.aC.cd*(Z0:ℝ):=by
  have:=(div_le_iff₀ ad.aC.fr).mp hcutReal
  simpa [mul_comm] using this
 have hZpos:(0:ℝ)< Z0:=by
  have hquot:0<
    2*ad.af.iv/ad.aC.cd:=
   div_pos (mul_pos (by norm_num) hCaffPos) ad.aC.fr
  exact hquot.trans_le hcutReal
 have hmLower:
   ad.aC.cd*(L:ℝ)< ((F.aG L).m:ℝ):=by
  rw [aa.m,hs]
  simpa only [Nat.cast_add,Nat.cast_one] using
   (Nat.lt_floor_add_one (ad.aC.cd*(L:ℝ)))
 have hmassLower:
   2*ad.af.iv*(L:ℝ)<
    ((F.aG L).m:ℝ)*(Z0:ℝ):=by
  have h₁:
    2*ad.af.iv*(L:ℝ)<=
     (ad.aC.cd*(Z0:ℝ))*L:=by
   exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg L)
  have h₂:
    (ad.aC.cd*(Z0:ℝ))*L<
     ((F.aG L).m:ℝ)*Z0:=by
   have:=mul_lt_mul_of_pos_right hmLower hZpos
   nlinarith
  exact h₁.trans_lt h₂
 have hlarge:
   ((F.aG L).m:ℝ)*(Z0:ℝ)< (F.aG L).a2 e:=by
  simpa only [Set.mem_ofPred_eq] using he.2
 have hexcessLower:
   2*ad.af.iv*(L:ℝ)<
    (F.aG L).a2 e:=hmassLower.trans hlarge
 have hexcessPos:0< (F.aG L).a2 e:=by
  have hbase:0< 2*ad.af.iv*(L:ℝ):=by positivity
  exact hbase.trans hexcessLower
 have hsk:(F.aG L).s<=e.1:=by
  by_contra hnot
  have hraw:(F.aG L).a5 e.1=0:=by
   simp [aa.a5,hnot]
  have hupper:=(F.aG L).eI e he.1
  rw [hraw,Nat.cast_zero] at hupper
  linarith
 have hrawUpper:=(F.aG L).eI e he.1
 have hrawReal:
   ad.af.iv*(L:ℝ)<
    ((F.aG L).a5 e.1:ℝ):=by
  have hdouble:
    ad.af.iv*(L:ℝ)<
     2*ad.af.iv*L:=by nlinarith
  exact hdouble.trans (hexcessLower.trans_le hrawUpper)
 have hfloorNonneg:
   0<=ad.af.iv*(L:ℝ):=by positivity
 have hfloorCross:
   Nat.floor (ad.af.iv*(L:ℝ))<
    (F.aG L).a5 e.1:=by
  exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hfloorNonneg) hrawReal)
 have hwordCross:
   Nat.floor (ad.af.iv*(L:ℝ))<
    ((F.aG L).aI e.1).span:=by
  simpa only [hl] using hfloorCross
 have hpLowerNat:
   Nat.floor (ad.af.iv*(L:ℝ))< p.span:=by
  rw [hpEq]
  exact al.ez _ _ hwordCross
 have hpLower:
   ad.af.iv*(L:ℝ)< (p.span:ℝ):=by
  have hnext:=
   Nat.lt_floor_add_one (ad.af.iv*(L:ℝ))
  have hsucc:Nat.floor (ad.af.iv*(L:ℝ))+1<=p.span:=
   Nat.succ_le_iff.mpr hpLowerNat
  exact hnext.trans_le (by exact_mod_cast hsucc)
 have hpCap:∀ g∈(F.aG L).aI e.1,
   g<=L+gap.bR+1:=hgap e.1 he.1.1
 have hpUpperNat:p.span<=
   Nat.floor (ad.af.iv*(L:ℝ))+
    (L+gap.bR+1):=by
  rw [hpEq]
  exact al.eD _ _ _ hpCap
 have hpUpper:(p.span:ℝ)<=
   (ad.af.iv+1)*(L:ℝ)+CQ:=by
  have hfloor:=Nat.floor_le hfloorNonneg
  dsimp [CQ]
  have hpUpperCast:(p.span:ℝ)<=
    (Nat.floor (ad.af.iv*(L:ℝ)):ℝ)+
     ((L:ℝ)+gap.bR+1):=by exact_mod_cast hpUpperNat
  nlinarith
 have hpSpanLe:p.span<=(F.aG L).a5 e.1:=by
  rw [←hl]
  rw [hpEq]
  exact al.kg _ _
 have hexcessEq:
   (F.aG L).a2 e=
    ((F.aG L).a5 e.1:ℝ)-e.2-
     (F.aG L).e4*(F.aG L).L:=by
  unfold aa.a2
  apply max_eq_left
  by_contra hnot
  have hle:
    ((F.aG L).a5 e.1:ℝ)-e.2-
      (F.aG L).e4*(F.aG L).L<=0:=
   le_of_not_ge hnot
  have hpositive:=hexcessPos
  rw [aa.a2,max_eq_right hle] at hpositive
  exact (lt_irrefl 0) hpositive
 have hthreshold:
   2*((F.aG L).L:ℝ)+(F.aG L).af.C0<=e.2:=
  he.1.2.1
 have hepsilon:
   0<=(F.aG L).e4*((F.aG L).L:ℝ):=
  mul_nonneg (F.aG L).f5 (Nat.cast_nonneg _)
 have hCQltL:CQ< (L:ℝ):=by
  dsimp [CQ]
  exact_mod_cast (show gap.bR+1< L by omega)
 have hremainingReal:
   (F.aG L).a2 e/2<=
    ((F.aG L).a5 e.1:ℝ)-p.span:=by
  rw [hexcessEq]
  rw [F.du]
  rw [F.du] at hthreshold hepsilon
  rw [hstruct] at hthreshold
  nlinarith
 have hcastSub:
   (((F.aG L).a5 e.1-p.span:ℕ):ℝ)=
    ((F.aG L).a5 e.1:ℝ)-p.span:=by
  exact Nat.cast_sub hpSpanLe
 constructor
 ·rw [F.du,hstruct]
  exact hpLower
 constructor
 ·rw [F.du,hstruct]
  exact hpUpper
 ·change (F.aG L).a2 e/2<=
   ((F.aG L).a5 e.1:ℝ)-(p.span:ℝ)
  exact hremainingReal
theorem kM (ad:br):
  ∀ Z0:ℕ,
   Nat.ceil
     (2*ad.af.iv/ad.aC.cd)<=Z0->
   ∃ error:ℕ->ℝ,Tendsto error atTop (𝓝 0)/\
   ∀ F:db,F.cW ad->
    ∀ᶠ L:ℕ in atTop,
     ((bf (F.aG L) Z0).card:ℝ)<=
      Real.rpow (F.aG L).X
       (aT (F.aG L).aC+error L):=by
 classical
 obtain ⟨CQ,hCQ,hfirst⟩:=gd ad
 intro Z0 hZ0
 refine ⟨e9 ad CQ,
  j8 ad CQ hCQ,?_⟩
 have hkappaHalf:
   ad.aC.cd/(ad.af.iv+1)<=1/2:=by
  simpa only [ad.c8] using
   ad.aC.ld
 have hkappaHalfStrict:
   ad.aC.cd/(ad.af.iv+1)< 1/2:=by
  apply lt_of_le_of_ne hkappaHalf
  intro heq
  have hentropy:
    au
      (ad.aC.cd/(ad.af.iv+1))=1:=by
   rw [heq]
   exact nc
  have hmargin:=ad.aC.li
  rw [ad.c8,hentropy] at hmargin
  nlinarith [ad.af.lf,ad.af.mi]
 intro F hF
 have halpha:=lp ad CQ hCQ
 have halphaHalf:∀ᶠ L:ℕ in atTop,
   bh ad CQ L<=1/2:=
  ((tendsto_order.1 halpha).2 _ hkappaHalfStrict).mono fun _ h=> h.le
 filter_upwards [hfirst Z0 hZ0 F hF,halphaHalf,
  eventually_ge_atTop 1] with L hfirstL halphaL hL
 let H:=bg ad CQ L
 have hspan:∀ p∈bf (F.aG L) Z0,p.span<=H:=by
  intro p hp
  rw [bf,Finset.mem_image] at hp
  rcases hp with ⟨k,hk,rfl⟩
  rw [bv,Finset.mem_filter] at hk
  rcases hk.2 with ⟨T,hT,hlarge⟩
  have he:(k,T)∈(F.aG L).dO Z0:=
   ⟨⟨hk.1,hT⟩,hlarge⟩
  have hup:=(hfirstL (k,T) he).2.1
  have hstruct:(F.aG L).af=ad.af:=
   (F.d9 L).trans hF.2.1
  rw [F.du,hstruct] at hup
  exact Nat.le_floor hup
 have hcardNat:=
  iN (F.aG L) Z0 H hspan
 have hm:(F.aG L).m=
   Nat.floor (ad.aC.cd*(L:ℝ))+1:=by
  rw [aa.m,F.jY,hF.2.2.1]
 have hH:2<=H+1:=by
  have hreal:(1:ℝ)<=
    (ad.af.iv+1)*(L:ℝ)+CQ:=by
   have hCaff:2< ad.af.iv:=ad.af.lf
   have hLreal:(1:ℝ)<=L:=by exact_mod_cast hL
   nlinarith
  have:1<=H:=by
   apply Nat.le_floor
   norm_num only [Nat.cast_one]
   exact hreal
  omega
 have halphaPos:0< bh ad CQ L:=by
  dsimp [bh]
  positivity
 have hr:(((F.aG L).m+1:ℕ):ℝ)<=
   bh ad CQ L*((H+1:ℕ):ℝ):=by
  rw [hm]
  dsimp [bh,H]
  have hden:(0:ℝ)<
    ((bg ad CQ L+1:ℕ):ℝ):=by positivity
  field_simp
  norm_num
 have hcomposition:=gH (H+1)
  ((F.aG L).m+1) (bh ad CQ L)
  hH halphaPos halphaL hr
 have hcardReal:((bf (F.aG L) Z0).card:ℝ)<=
   (((H+1:ℕ):ℝ)^2)*
    Real.rpow 2
     (((H+1:ℕ):ℝ)*
      au (bh ad CQ L)):=by
  calc
   ((bf (F.aG L) Z0).card:ℝ)<=
     ((∑ r∈Finset.Icc 0 (F.aG L).m,H.choose r:ℕ):ℝ):=by
    exact_mod_cast hcardNat
   _=((∑ q∈Finset.Icc 1 ((F.aG L).m+1),
     H.choose (q-1):ℕ):ℝ):=by
    rw [gY]
   _<=(((H+1:ℕ):ℝ)^2)*
     Real.rpow 2
      (((H+1:ℕ):ℝ)*
       au (bh ad CQ L)):=by
    simpa only [Nat.add_sub_cancel] using hcomposition
 rw [F.gO,hF.2.2.1,aa.X,F.du,a4]
 apply hcardReal.trans
 have hLpos:(0:ℝ)< L:=by exact_mod_cast hL
 have hL0:(L:ℝ)≠0:=ne_of_gt hLpos
 have hlog2pos:0< Real.log 2:=Real.log_pos (by norm_num)
 have hlog2:Real.log 2≠0:=ne_of_gt hlog2pos
 have hHreal:(0:ℝ)< ((H+1:ℕ):ℝ):=by positivity
 have hbase:(0:ℝ)< (((2^L:ℕ):ℝ)):=by positivity
 have hrpowTwo:Real.rpow 2
   (((H+1:ℕ):ℝ)*
    au (bh ad CQ L))=
   Real.exp (Real.log 2*
    (((H+1:ℕ):ℝ)*
     au (bh ad CQ L))):=
  Real.rpow_def_of_pos (x:=2) (by norm_num) _
 have hrpowBase:Real.rpow (((2^L:ℕ):ℝ))
   (aT ad.aC+e9 ad CQ L)=
   Real.exp (Real.log (((2^L:ℕ):ℝ))*
    (aT ad.aC+e9 ad CQ L)):=
  Real.rpow_def_of_pos (x:=(((2^L:ℕ):ℝ))) hbase _
 rw [hrpowTwo,hrpowBase]
 have hpolyExp:(((H+1:ℕ):ℝ)^2)=
   Real.exp (2*Real.log (((H+1:ℕ):ℝ))):=by
  calc
   (((H+1:ℕ):ℝ)^2)=
     Real.exp (Real.log (((H+1:ℕ):ℝ)^2)):=
    (Real.exp_log (pow_pos hHreal 2)).symm
   _=Real.exp (2*Real.log (((H+1:ℕ):ℝ))):=by
    rw [Real.log_pow]
    norm_num
 rw [hpolyExp,←Real.exp_add]
 apply Real.exp_le_exp.mpr
 have hcastPow:(((2^L:ℕ):ℝ))=(2:ℝ)^L:=by norm_num
 rw [hcastPow,Real.log_pow]
 have herror:e9 ad CQ L=
   |(((H+1:ℕ):ℝ)/(L:ℝ))*
     au (bh ad CQ L)-
    aT ad.aC|+
    2*Real.log (((H+1:ℕ):ℝ))/
     ((L:ℝ)*Real.log 2):=by
  simp only [e9,Nat.ne_of_gt hL,if_false,H,
   bg]
 rw [herror]
 have habs:=le_abs_self
  ((((H+1:ℕ):ℝ)/(L:ℝ))*
   au (bh ad CQ L)-
   aT ad.aC)
 have hmainLe:
   (((H+1:ℕ):ℝ)/(L:ℝ))*
     au (bh ad CQ L)<=
    aT ad.aC+
     |(((H+1:ℕ):ℝ)/(L:ℝ))*
      au (bh ad CQ L)-
      aT ad.aC|:=by
  linarith
 have hscalePos:0< (L:ℝ)*Real.log 2:=mul_pos hLpos hlog2pos
 have hscaled:=mul_le_mul_of_nonneg_left hmainLe hscalePos.le
 have hpolyCancel:
   ((L:ℝ)*Real.log 2)*
     (2*Real.log (((H+1:ℕ):ℝ))/
      ((L:ℝ)*Real.log 2))=
    2*Real.log (((H+1:ℕ):ℝ)):=by
  field_simp [hL0,hlog2]
 have hentropyScale:
   Real.log 2*
     (((H+1:ℕ):ℝ)*
      au (bh ad CQ L))=
    ((L:ℝ)*Real.log 2)*
     ((((H+1:ℕ):ℝ)/(L:ℝ))*
      au (bh ad CQ L)):=by
  field_simp [hL0]
 calc
  2*Real.log (((H+1:ℕ):ℝ))+
    Real.log 2*
     (((H+1:ℕ):ℝ)*
      au (bh ad CQ L))=
   2*Real.log (((H+1:ℕ):ℝ))+
    ((L:ℝ)*Real.log 2)*
     ((((H+1:ℕ):ℝ)/(L:ℝ))*
      au (bh ad CQ L)):=by
   rw [hentropyScale]
  _<=2*Real.log (((H+1:ℕ):ℝ))+
    ((L:ℝ)*Real.log 2)*
     (aT ad.aC+
      |(((H+1:ℕ):ℝ)/(L:ℝ))*
       au (bh ad CQ L)-
       aT ad.aC|):=
   by simpa [add_comm] using
    add_le_add_left hscaled (2*Real.log (((H+1:ℕ):ℝ)))
  _=((L:ℝ)*Real.log 2)*
    (aT ad.aC+
     (|(((H+1:ℕ):ℝ)/(L:ℝ))*
       au (bh ad CQ L)-
       aT ad.aC|+
      2*Real.log (((H+1:ℕ):ℝ))/
       ((L:ℝ)*Real.log 2))):=by
   calc
    2*Real.log (((H+1:ℕ):ℝ))+
      ((L:ℝ)*Real.log 2)*
       (aT ad.aC+
        |(((H+1:ℕ):ℝ)/(L:ℝ))*
         au (bh ad CQ L)-
         aT ad.aC|)=
     ((L:ℝ)*Real.log 2)*aT ad.aC+
      ((L:ℝ)*Real.log 2)*
       |(((H+1:ℕ):ℝ)/(L:ℝ))*
        au (bh ad CQ L)-
        aT ad.aC|+
      2*Real.log (((H+1:ℕ):ℝ)):=by ring
    _=((L:ℝ)*Real.log 2)*aT ad.aC+
      ((L:ℝ)*Real.log 2)*
       |(((H+1:ℕ):ℝ)/(L:ℝ))*
        au (bh ad CQ L)-
        aT ad.aC|+
      ((L:ℝ)*Real.log 2)*
       (2*Real.log (((H+1:ℕ):ℝ))/
        ((L:ℝ)*Real.log 2)):=by rw [hpolyCancel]
    _=((L:ℝ)*Real.log 2)*
      (aT ad.aC+
       (|(((H+1:ℕ):ℝ)/(L:ℝ))*
         au (bh ad CQ L)-
         aT ad.aC|+
        2*Real.log (((H+1:ℕ):ℝ))/
         ((L:ℝ)*Real.log 2))):=by ring
theorem m4 (ad:br):
  ∀ Z0:ℕ,
   Nat.ceil
     (2*ad.af.iv/ad.aC.cd)<=Z0->
   ∀ F:db,F.cW ad->
   (fun L=> cv (F.aG L) Z0)=o[atTop]
    (fun L=>
     ((F.aG L).m:ℝ)*(F.aG L).X*
      aK (F.aG L)):=by
 classical
 intro Z0 hZ0 F hF
 obtain ⟨gap⟩:=fT ad.Q ad.kH
 obtain ⟨error,herrorZero,hcount⟩:=
  kM ad Z0 hZ0
 let Δ:ℝ:=aT ad.aC
 let δ:ℝ:=1/2-ad.af.rho-Δ
 let d:ℝ:=δ/2
 have hΔ:Δ< 1/2-3*ad.af.rho:=by
  dsimp [Δ,aT]
  simpa only [ad.c8] using
   ad.aC.li
 have hδ:0< δ:=by
  dsimp [δ]
  have hrho:=ad.af.mi
  linarith
 have hd:0< d:=by dsimp [d];linarith
 have herrorSmall:∀ᶠ L:ℕ in atTop,error L<=d:=
  ((tendsto_order.1 herrorZero).2 d hd).mono fun _ h=> h.le
 have hnatTop:Tendsto (fun L:ℕ=> (L:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop
 let b:ℝ:=Real.log 2*d
 have hb:0< b:=mul_pos (Real.log_pos (by norm_num)) hd
 have hpolyExp:
   Tendsto (fun L:ℕ=> (L:ℝ)/Real.exp (b*(L:ℝ)))
    atTop (𝓝 0):=by
  have hlittle:=
   (isLittleO_pow_exp_pos_mul_atTop 1 hb).comp_tendsto hnatTop
  simpa only [Function.comp_apply,pow_one] using
   hlittle.tendsto_div_nhds_zero
 have hexpTop:Tendsto (fun L:ℕ=> Real.exp (b*(L:ℝ)))
   atTop atTop:=by
  exact Real.tendsto_exp_atTop.comp
   (Filter.Tendsto.const_mul_atTop hb hnatTop)
 have hconstExp:Tendsto
   (fun L:ℕ=> ((gap.bR:ℝ)+1)/
    Real.exp (b*(L:ℝ))) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop hexpTop
 have hdecayExp:Tendsto
   (fun L:ℕ=> ((L:ℝ)+gap.bR+1)/
    Real.exp (b*(L:ℝ))) atTop (𝓝 0):=by
  simpa only [add_div,zero_add,add_assoc] using
   hpolyExp.add hconstExp
 have hrpowExp:∀ L:ℕ,
   Real.rpow (a4 L) d=Real.exp (b*(L:ℝ)):=by
  intro L
  have hdyadic:(0:ℝ)< a4 L:=by
   rw [a4]
   positivity
  rw [Real.rpow_eq_pow,Real.rpow_def_of_pos
   (x:=(a4 L:ℝ)) (y:=d) hdyadic]
  simp only [a4,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  dsimp [b]
  ring_nf
 have hdecay:Tendsto
   (fun L:ℕ=> ((L:ℝ)+gap.bR+1)/
    Real.rpow (a4 L) d) atTop (𝓝 0):=by
  simpa only [hrpowExp] using hdecayExp
 apply IsLittleO.of_bound
 intro c hc
 have hdecayC:∀ᶠ L:ℕ in atTop,
   ((L:ℝ)+gap.bR+1)/
     Real.rpow (a4 L) d<=c:=
  ((tendsto_order.1 hdecay).2 c hc).mono fun _ h=> h.le
 filter_upwards [cR ad gap F hF,
  hcount F hF,herrorSmall,hdecayC,eventually_ge_atTop 1]
   with L hgap hprefixCount herrorL hdecayL hL
 let W:=F.aG L
 let G:ℕ:=L+gap.bR+1
 have hWstruct:W.af=ad.af:=
  (F.d9 L).trans hF.2.1
 have hWentropy:W.aC=ad.aC:=
  (F.gO L).trans hF.2.2.1
 have hlevel:W.L=L:=F.du L
 have hX:W.X=a4 L:=by rw [aa.X,hlevel]
 have hXpos:0< (W.X:ℝ):=by
  rw [hX,a4]
  positivity
 have hXone:(1:ℝ)<=W.X:=by
  rw [hX,a4]
  exact_mod_cast (Left.one_le_pow_of_le (by norm_num:(1:ℕ)<=2) L)
 have hGnonneg:(0:ℝ)<=G:=by positivity
 have hmnonneg:(0:ℝ)<=W.m:=by positivity
 have hlengthNonneg:0<=aK W:=by
  unfold aK
  exact mul_nonneg W.af.la.le (Nat.cast_nonneg _)
 have hrareBound:∀ e∈bs W Z0,
   W.a2 e<=((W.m:ℝ)*G):=by
  intro e he
  have hexcess:=W.eI e he.1.1
  have hsum:(W.aI e.1).sum<=
    (W.aI e.1).length*G:=by
   simpa [nsmul_eq_mul] using
    List.sum_le_card_nsmul (W.aI e.1) G
     (hgap e.1 he.1.1.1)
  have hlen:(W.aI e.1).length<=W.m:=by
   unfold aa.aI
   split
   ·simp [d8,aa.ly,aa.m]
   ·exact Nat.zero_le _
  have hspan:W.a5 e.1<=W.m*G:=by
   rw [←hl]
   exact hsum.trans (Nat.mul_le_mul_right G hlen)
  exact hexcess.trans (by exact_mod_cast hspan)
 have hmass:=mw W Z0 ((W.m:ℝ)*G)
  (mul_nonneg hmnonneg hGnonneg) hrareBound
 have hanchors:=mQ W Z0
 have hcountW:((bf W Z0).card:ℝ)<=
   Real.rpow W.X (Δ+error L):=by
  simpa only [W,hWentropy,Δ] using hprefixCount
 have hcutoff:aD W=
   Real.rpow W.X (1/2+ad.af.rho):=by
  unfold aD
  rw [hWstruct]
 have hanchorEstimate:((di W Z0).card:ℝ)<=
   Real.rpow W.X
    (Δ+error L+(1/2+ad.af.rho)):=by
  calc
   ((di W Z0).card:ℝ)<=
     ((bf W Z0).card:ℝ)*aD W:=hanchors
   _<=Real.rpow W.X (Δ+error L)*aD W:=by
    exact mul_le_mul_of_nonneg_right hcountW
     (by unfold aD;exact Real.rpow_nonneg hXpos.le _)
   _=Real.rpow W.X
     (Δ+error L+(1/2+ad.af.rho)):=by
    rw [hcutoff]
    exact (Real.rpow_add hXpos _ _).symm
 have hexponent:
   Δ+error L+(1/2+ad.af.rho)<=1-d:=by
  dsimp [δ,d] at hδ hd herrorL ⊢
  linarith
 have hrpowExponent:Real.rpow W.X
   (Δ+error L+(1/2+ad.af.rho))<=
   Real.rpow W.X (1-d):=
  Real.rpow_le_rpow_of_exponent_le hXone hexponent
 have hanchorFinal:((di W Z0).card:ℝ)<=
   W.X/Real.rpow W.X d:=by
  calc
   ((di W Z0).card:ℝ)<=
     Real.rpow W.X
      (Δ+error L+(1/2+ad.af.rho)):=
    hanchorEstimate
   _<=Real.rpow W.X (1-d):=hrpowExponent
   _=W.X/Real.rpow W.X d:=by
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_sub hXpos 1 d,Real.rpow_one]
 have hdecayW:(G:ℝ)/Real.rpow W.X d<=c:=by
  rw [hX]
  simpa only [G,Nat.cast_add,Nat.cast_one] using hdecayL
 have hmassFinal:cv W Z0<=
   c*((W.m:ℝ)*W.X*aK W):=by
  calc
   cv W Z0<=
     ((W.m:ℝ)*G)*(di W Z0).card*
      aK W:=hmass
   _<=((W.m:ℝ)*G)*
     (W.X/Real.rpow W.X d)*aK W:=by
    gcongr
   _=((W.m:ℝ)*W.X*aK W)*
     ((G:ℝ)/Real.rpow W.X d):=by ring
   _<=((W.m:ℝ)*W.X*aK W)*c:=by
    gcongr
   _=c*((W.m:ℝ)*W.X*aK W):=by ring
 have hmassNonneg:0<=cv W Z0:=by
  unfold cv eP e7.toReal
  exact ENNReal.toReal_nonneg
 simpa only [Real.norm_eq_abs,abs_of_nonneg hmassNonneg,
  abs_of_nonneg (mul_nonneg (mul_nonneg hmnonneg hXpos.le)
   hlengthNonneg),W] using hmassFinal
theorem l9 (Q:ℕ) (hQ:0< Q):
  ∃ bR:ℕ,∀ R:bq,R.eta.den=Q->
   ∀ x g:ℕ,gx R.S x g->
    g<=Nat.log 2 (x+1)+bR:=by
 obtain ⟨gap⟩:=fT Q hQ
 obtain ⟨xexp,hexp⟩:=eM Q
 let Bearly:=max xexp (max gap.x0 1)
 refine ⟨max gap.bR Bearly,?_⟩
 intro R hden x g hgap
 by_cases hx:gap.x0<=x
 ·have h:=gap.bound R hden x hx g hgap
  have hlog:Nat.log 2 x<=Nat.log 2 (x+1):=
   Nat.log_mono_right (by omega)
  omega
 ·have hgEarly:g< Bearly:=by
   by_contra hnot
   have hB:Bearly<=g:=Nat.le_of_not_gt hnot
   have hxg:x< g:=by
    have hxx0:x< gap.x0:=Nat.lt_of_not_ge hx
    exact hxx0.trans_le ((le_max_left gap.x0 1).trans
     ((le_max_right xexp (max gap.x0 1)).trans hB))
   have hg1:1<=g:=
    (le_max_right gap.x0 1).trans
     ((le_max_right xexp (max gap.x0 1)).trans hB)
   have hlinear:Q*(x+g+1)<=3*Q*g:=by
    have hsum:x+g+1<=3*g:=by omega
    nlinarith
   have hpower:=mq R x g hgap
   rw [hden] at hpower
   have hstrict:=hexp g ((le_max_left xexp (max gap.x0 1)).trans hB)
   omega
  have hmax:Bearly<=max gap.bR Bearly:=le_max_right _ _
  omega
def fF (Q x:ℕ) (r:ℤ):al->ℤ
 | []=> r
 | g::gs=> fF Q (x+g)
   ((2:ℤ)^g*r-(Q:ℤ)*(x+g)) gs
private theorem mM (g:ℕ) (w:al):
  c1 (g::w)=2^w.span+c1 w:=by
 simp [c1,List.range_succ_eq_map,al.span,
  al.dX,Function.comp_def,Nat.add_sub_add_left]
private theorem lu (Q x y:ℕ) (r s:ℤ)
  (w:al):
  fF Q y s w-fF Q x r w=
   (2:ℤ)^w.span*(s-r)-
    (Q:ℤ)*c1 w*((y:ℤ)-x):=by
 induction w generalizing x y r s with
 | nil=> simp [fF,al.span,c1]
 | cons g w ih=>
   simp only [fF]
   rw [ih]
   rw [mM]
   simp only [al.span,List.sum_cons,pow_add]
   push_cast
   ring
def aA {S:Set ℕ} (e:bB S)
  (i n:ℕ):al:=
 (List.range n).map fun j=> a8 e (i+j)
theorem eJ {S:Set ℕ}
  (e:bB S) (i n:ℕ):
  aA e i (n+1)=
   a8 e i::aA e (i+1) n:=by
 unfold aA
 rw [List.range_succ_eq_map]
 simp [Nat.add_comm,Nat.add_left_comm]
theorem fz {S:Set ℕ}
  (e:bB S) (i n:ℕ):
  (aA e i n).span=e.a (i+n)-e.a i:=by
 unfold aA al.span
 rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
 have htel:=gV e i (i+n) (by omega)
 rw [Finset.sum_Ico_eq_sum_range] at htel
 simpa using htel
theorem jH (R:bq)
  (e:bB R.S) (i n:ℕ):
  fF R.eta.den (e.a i) (bF R (e.a i))
    (aA e i n)=
   bF R (e.a (i+n)):=by
 induction n generalizing i with
 | zero=> simp [aA,fF]
 | succ n ih=>
   rw [show n+1=n.succ by rfl,eJ]
   simp only [fF]
   have hgap:=cX e i
   have hupdate:
     (2:ℤ)^a8 e i*bF R (e.a i)-
       (R.eta.den:ℤ)*(e.a i+a8 e i)=
      bF R (e.a i+a8 e i):=by
    exact (fS R (e.a i)
     (a8 e i) hgap).symm
   rw [hupdate]
   have hend:e.a i+a8 e i=e.a (i+1):=by
    simp only [a8]
    exact Nat.add_sub_of_le
     (e.b8 (Nat.lt_succ_self i)).le
   rw [hend]
   simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (i+1)
theorem dc
  (W:aa) (Z0 k:ℕ) (p:al)
  (hk:k∈bv W Z0)
  (hp:ak W k=p):
  p=aA W.ag (k-W.s) p.length:=by
 have hsk:W.s<=k:=dS W Z0 k hk
 have hprefix:p.IsPrefix (W.aI k):=by
  rw [←hp]
  exact al.bX _ _
 rcases hprefix with ⟨tail,c9⟩
 have hlen:p.length<=W.s+1:=by
  have hlength:=congrArg List.length c9
  have hlength':p.length+tail.length=W.s+1:=by
   simpa [aa.aI,hsk,
    aa.ly,d8] using hlength
  omega
 have htake:=congrArg (List.take p.length) c9
 rw [List.take_append_of_le_length (le_refl p.length)] at htake
 rw [aa.aI,dif_pos hsk,
  aa.ly,d8] at htake
 unfold aA
 simpa [←List.map_take,List.take_range,hlen] using htake
private theorem k5
  (W:aa) (Z0:ℕ) (p:al)
  (k₁ k₂:ℕ) (hk₁:k₁∈bv W Z0)
  (hk₂:k₂∈bv W Z0)
  (hp₁:ak W k₁=p)
  (hp₂:ak W k₂=p):
  let x₁:=W.ag.a (k₁-W.s)+p.span
  let x₂:=W.ag.a (k₂-W.s)+p.span
  bF W.ar x₂-bF W.ar x₁=
   (2:ℤ)^p.span*
    (bF W.ar (W.ag.a (k₂-W.s))-
     bF W.ar (W.ag.a (k₁-W.s)))-
   (W.ar.eta.den:ℤ)*c1 p*
    ((x₂:ℤ)-x₁):=by
 dsimp only
 have hpword₁:=dc W Z0 k₁ p hk₁ hp₁
 have hpword₂:=dc W Z0 k₂ p hk₂ hp₂
 let i₁:=k₁-W.s
 let i₂:=k₂-W.s
 have hspan₁:=fz W.ag i₁ p.length
 have hspan₂:=fz W.ag i₂ p.length
 rw [←hpword₁] at hspan₁
 rw [←hpword₂] at hspan₂
 have hmono₁:W.ag.a i₁<=W.ag.a (i₁+p.length):=
  W.ag.b8.monotone (by omega)
 have hmono₂:W.ag.a i₂<=W.ag.a (i₂+p.length):=
  W.ag.b8.monotone (by omega)
 have hend₁:W.ag.a i₁+p.span=
   W.ag.a (i₁+p.length):=by omega
 have hend₂:W.ag.a i₂+p.span=
   W.ag.a (i₂+p.length):=by omega
 have hcarry₁:=jH W.ar W.ag i₁ p.length
 have hcarry₂:=jH W.ar W.ag i₂ p.length
 dsimp [i₁] at hpword₁ hspan₁ hmono₁ hend₁ hcarry₁
 dsimp [i₂] at hpword₂ hspan₂ hmono₂ hend₂ hcarry₂
 rw [←hpword₁,←hend₁] at hcarry₁
 rw [←hpword₂,←hend₂] at hcarry₂
 have hdiff:=lu W.ar.eta.den
  (W.ag.a i₁) (W.ag.a i₂)
  (bF W.ar (W.ag.a i₁))
  (bF W.ar (W.ag.a i₂)) p
 rw [hcarry₁,hcarry₂] at hdiff
 dsimp [i₁,i₂] at hdiff ⊢
 convert hdiff using 1
 ring_nf
private def c4 (W:aa) (p:al) (k:ℕ):ℤ:=
 W.ag.a (k-W.s)+p.span
private def ey (W:aa) (p:al) (k:ℕ):ℤ:=
 bF W.ar (W.ag.a (k-W.s)+p.span)
private theorem f8
  (W:aa) (Z0:ℕ) (p:al)
  (k₁ k₂:ℕ) (hk₁:k₁∈bv W Z0)
  (hk₂:k₂∈bv W Z0)
  (hp₁:ak W k₁=p)
  (hp₂:ak W k₂=p):
  (c4 W p k₂-c4 W p k₁,
   ey W p k₂-ey W p k₁)∈
   fJ
    ((W.ar.eta.den:ℤ)*c1 p) (2^p.span):=by
 have hdiff:=k5 W Z0 p k₁ k₂
  hk₁ hk₂ hp₁ hp₂
 dsimp only at hdiff
 unfold fJ c4 ey
 change Int.ModEq (2^p.span:ℤ)
  ((W.ar.eta.den:ℤ)*c1 p*
    ((W.ag.a (k₂-W.s):ℤ)+p.span-
     ((W.ag.a (k₁-W.s):ℤ)+p.span))+
   (bF W.ar (W.ag.a (k₂-W.s)+p.span)-
    bF W.ar (W.ag.a (k₁-W.s)+p.span))) 0
 rw [Int.modEq_zero_iff_dvd]
 refine ⟨bF W.ar (W.ag.a (k₂-W.s))-
  bF W.ar (W.ag.a (k₁-W.s)),?_⟩
 rw [hdiff]
 push_cast
 ring
private theorem nN (n:ℕ):n<=2^n:=by
 induction n with
 | zero=> simp
 | succ n ih=>
   rw [pow_succ]
   have hone:1<=2^n:=Nat.one_le_two_pow
   omega
private theorem nM
  (W:aa) (Z0:ℕ) (p:al) (bR:ℕ)
  (hglobal:∀ R:bq,
   R.eta.den=W.ar.eta.den->∀ x g:ℕ,
    gx R.S x g->g<=Nat.log 2 (x+1)+bR)
  (k:ℕ) (hk:k∈bv W Z0)
  (hp:ak W k=p):
  (c4 W p k).natAbs<=(bR+5)*W.X:=by
 classical
 have hkAnchor:k∈W.bH:=by
  rw [bv,Finset.mem_filter] at hk
  exact hk.1
 have hsk:W.s<=k:=dS W Z0 k hk
 have hpPrefix:p.IsPrefix (W.aI k):=by
  rw [←hp]
  exact al.bX _ _
 have hpSpan:p.span<=W.a5 k:=by
  rcases hpPrefix with ⟨tail,c9⟩
  have hspanEq:(W.aI k).span=W.a5 k:=by
   unfold aa.aI aa.a5
   split<;> rfl
  rw [←hspanEq]
  rw [←c9]
  simp only [al.span,List.sum_append]
  omega
 have hkData:=Finset.mem_filter.mp hkAnchor
 have hkUpper:W.ag.a k<=2*W.X:=hkData.2.2
 have hgap:=hglobal W.ar rfl (W.ag.a k)
  (a8 W.ag k) (cX W.ag k)
 have hXone:1<=W.X:=by
  unfold aa.X a4
  exact Nat.one_le_two_pow
 have harg:W.ag.a k+1<=4*W.X:=by omega
 have hlog:Nat.log 2 (W.ag.a k+1)<=W.L+2:=by
  calc
   Nat.log 2 (W.ag.a k+1)<=Nat.log 2 (4*W.X):=
    Nat.log_mono_right harg
   _=W.L+2:=by
    rw [aa.X,a4,
     show 4*2^W.L=2^(W.L+2) by
      rw [pow_add]
      norm_num
      ring]
    exact Nat.log_pow Nat.one_lt_two (W.L+2)
 have hnext:W.ag.a (k+1)=
   W.ag.a k+a8 W.ag k:=by
  simp only [a8]
  exact (Nat.add_sub_of_le
   (W.ag.b8 (Nat.lt_succ_self k)).le).symm
 have hendpoint:(c4 W p k).natAbs<=
   W.ag.a (k+1):=by
  have hraw:=mD W k hsk
  have hmono:W.ag.a (k-W.s)<=W.ag.a (k+1):=
   W.ag.b8.monotone (by omega)
  change W.ag.a (k-W.s)+p.span<=W.ag.a (k+1)
  omega
 have hLpow:W.L<=W.X:=by
  rw [aa.X,a4]
  exact nN W.L
 have hboundNext:W.ag.a (k+1)<=(bR+5)*W.X:=by
  rw [hnext]
  have hgap':a8 W.ag k<=W.L+2+bR:=
   hgap.trans (Nat.add_le_add_right hlog bR)
  nlinarith
 exact hendpoint.trans hboundNext
private theorem m5
  (W:aa) (p:al) (Cx:ℕ) (k:ℕ)
  (_hx:0<=c4 W p k)
  (hxle:c4 W p k<=(Cx:ℤ)*W.X):
  0<=ey W p k/\
   ey W p k<=
    (W.ar.eta.den:ℤ)*(Cx+2)*W.X:=by
 have hcarry:=ia W.ar
 have hXone:(1:ℤ)<=W.X:=by
  unfold aa.X a4
  exact_mod_cast Nat.one_le_two_pow
 unfold c4 at hxle
 unfold ey
 constructor
 ·exact hcarry.2.1 _
 ·have hup:=hcarry.2.2.1
   (W.ag.a (k-W.s)+p.span)
  have hQnonneg:(0:ℤ)<=W.ar.eta.den:=by positivity
  calc
   bF W.ar (W.ag.a (k-W.s)+p.span)<=
     (W.ar.eta.den:ℤ)*
      (W.ag.a (k-W.s)+p.span+2):=hup
   _<=(W.ar.eta.den:ℤ)*(Cx+2)*W.X:=by
    nlinarith
private theorem ac.iC
  (line:ac) (ch:Int.gcd line.H line.K=1)
  (x r:ℤ)
  (hdirection:line.H*(r-line.C)=line.K*(x-line.A)):
  line.dm x r:=by
 have hdvdMul:line.H ∣ line.K*(x-line.A):=by
  exact ⟨r-line.C,hdirection.symm⟩
 have hdvd:line.H ∣ x-line.A:=
  Int.dvd_of_dvd_mul_right_of_gcd_one hdvdMul ch
 rcases hdvd with ⟨t,ht⟩
 refine ⟨t,?_,?_⟩
 ·linarith
 ·have hHne:line.H≠0:=ne_of_gt line.gD
  apply mul_left_cancel₀ hHne
  calc
   line.H*r=line.H*line.C+line.K*(x-line.A):=by
    linarith
   _=line.H*(line.C+line.K*t):=by
    rw [ht]
    ring
private theorem mH
  (Bx Br:ℤ) (hBx:0<=Bx) (hBr:0<=Br)
  (x₀ r₀ x₁ r₁ x₂ r₂:ℤ)
  (hx₀:0<=x₀) (hx₀':x₀<=Bx)
  (hx₁:0<=x₁) (hx₁':x₁<=Bx)
  (hx₂:0<=x₂) (hx₂':x₂<=Bx)
  (hr₀:0<=r₀) (hr₀':r₀<=Br)
  (hr₁:0<=r₁) (hr₁':r₁<=Br)
  (hr₂:0<=r₂) (hr₂':r₂<=Br):
  |mc (x₁-x₀,r₁-r₀) (x₂-x₀,r₂-r₀)|<=
   2*Bx*Br:=by
 have hdx₁:|x₁-x₀|<=Bx:=by rw [abs_le];constructor<;> linarith
 have hdx₂:|x₂-x₀|<=Bx:=by rw [abs_le];constructor<;> linarith
 have hdr₁:|r₁-r₀|<=Br:=by rw [abs_le];constructor<;> linarith
 have hdr₂:|r₂-r₀|<=Br:=by rw [abs_le];constructor<;> linarith
 unfold mc
 calc
  |(x₁-x₀)*(r₂-r₀)-(r₁-r₀)*(x₂-x₀)|<=
    |(x₁-x₀)*(r₂-r₀)|+|(r₁-r₀)*(x₂-x₀)|:=
   abs_sub _ _
  _=|x₁-x₀| *|r₂-r₀|+|r₁-r₀| *|x₂-x₀|:=by
   rw [abs_mul,abs_mul]
  _<=Bx*Br+Br*Bx:=by gcongr
  _=2*Bx*Br:=by ring
private theorem jz
  (A:ℤ) (M D:ℕ) (hM:1<=M) (hlarge:D< M)
  (z₁ z₂:ℤ × ℤ)
  (hz₁:z₁∈fJ A M)
  (hz₂:z₂∈fJ A M)
  (hdetBound:|mc z₁ z₂|<=D):
  mc z₁ z₂=0:=by
 obtain ⟨q,hq⟩:=nI A M hM z₁ z₂ hz₁ hz₂
 by_contra hdet
 have hqne:q≠0:=by
  intro hzero
  rw [hzero,mul_zero] at hq
  exact hdet hq
 have hqabs:(1:ℤ)<=|q|:=Int.one_le_abs hqne
 have hMnonneg:(0:ℤ)<=M:=by positivity
 have hMle:(M:ℤ)<=|mc z₁ z₂|:=by
  rw [hq,abs_mul,abs_of_nonneg hMnonneg]
  nlinarith
 have hlargeInt:(D:ℤ)< M:=by exact_mod_cast hlarge
 have hboundInt:|mc z₁ z₂|<=(D:ℤ):=by exact_mod_cast hdetBound
 linarith
theorem lh (Q:ℕ) (hQ:0< Q):
  ∃ Cline:ℕ,∃ Clock:ℝ,0< Clock/\∀ W:aa,
   W.ar.eta.den=Q->∀ Z0:ℕ,∀ p:al,
   p∈bf W Z0->
   2*W.L+Cline< p.span->cf W Z0 p->
   ∃ line:ac,
    cD W Z0 p line/\
    Int.gcd line.H line.K=1/\
    (line.H:ℝ)<=Clock*W.X/aD W:=by
 classical
 obtain ⟨bR,hglobal⟩:=l9 Q hQ
 let Cx:ℕ:=bR+5
 let Cr:ℕ:=Q*(Cx+2)
 let D:ℕ:=2*Cx*Cr
 have hpowTop:Tendsto (fun n:ℕ=> (2:ℕ)^n) atTop atTop:=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
 have hevent:∀ᶠ n:ℕ in atTop,D< 2^n:=
  hpowTop.eventually_gt_atTop D
 obtain ⟨Cline,hClineAll⟩:=eventually_atTop.1 hevent
 have hCline:D< 2^Cline:=hClineAll Cline le_rfl
 let Clock:ℝ:=2*Cx+1
 refine ⟨Cline,Clock,by dsimp [Clock];positivity,?_⟩
 intro W hden Z0 p hpSet hpLong hfrequent
 let fibre:Finset ℕ:=
  (bv W Z0).filter fun k=> ak W k=p
 have hfreqCard:aD W<=(fibre.card:ℝ):=by
  simpa only [cf,eF,fibre] using hfrequent
 have hXposNat:0< W.X:=by
  unfold aa.X a4
  positivity
 have hXpos:(0:ℝ)< W.X:=by exact_mod_cast hXposNat
 have hXoneNat:1<=W.X:=Nat.one_le_iff_ne_zero.mpr hXposNat.ne'
 have hXone:(1:ℝ)<=W.X:=by exact_mod_cast hXoneNat
 have hfreqPos:0< aD W:=by
  unfold aD
  exact Real.rpow_pos_of_pos hXpos _
 have hfreqLeX:aD W<=(W.X:ℝ):=by
  unfold aD
  calc
   Real.rpow W.X (1/2+W.af.rho)<=Real.rpow W.X 1:=by
    apply Real.rpow_le_rpow_of_exponent_le hXone
    nlinarith [W.af.ov]
   _=W.X:=by simp [Real.rpow_eq_pow]
 rw [bf,Finset.mem_image] at hpSet
 rcases hpSet with ⟨kbase,hkbase,hpbase⟩
 have hkbaseF:kbase∈fibre:=by
  change kbase∈(bv W Z0).filter fun k=>
   ak W k=p
  rw [Finset.mem_filter]
  exact ⟨hkbase,hpbase⟩
 by_cases hcard:fibre.card<=1
 ·let x₀:=c4 W p kbase
  let r₀:=ey W p kbase
  let line:ac:=
   {A:=x₀
    C:=r₀
    H:=1
    K:=0
    gD:=by norm_num}
  have hline:cD W Z0 p line:=by
   intro k hk hpk
   have hkF:k∈fibre:=by
    change k∈(bv W Z0).filter fun j=>
     ak W j=p
    rw [Finset.mem_filter]
    exact ⟨hk,hpk⟩
   have hEq:k=kbase:=by
    exact (Finset.card_le_one.mp hcard) k hkF kbase hkbaseF
   subst k
   refine ⟨0,?_,?_⟩<;>
    simp [line,x₀,r₀,c4,ey]
  have ch:Int.gcd line.H line.K=1:=by
   simp [line,Int.gcd_def]
  have hfreqOne:aD W<=1:=
   hfreqCard.trans (by exact_mod_cast hcard)
  have hClockOne:(1:ℝ)<=Clock:=by
   dsimp [Clock,Cx]
   have:(0:ℝ)<=bR:=by positivity
   nlinarith
  have hbound:(line.H:ℝ)<=
    Clock*W.X/aD W:=by
   rw [le_div_iff₀ hfreqPos]
   dsimp [line]
   have hprod:(1:ℝ)<=Clock*W.X:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr hClockOne)
     (sub_nonneg.mpr hXone)]
   simpa using hfreqOne.trans hprod
  exact ⟨line,hline,ch,hbound⟩
 ·have hcardTwo:1< fibre.card:=by omega
  obtain ⟨k₀,hk₀F,k₁,hk₁F,hkne⟩:=
   Finset.one_lt_card.mp hcardTwo
  obtain ⟨ka,hkaF,kb,hkbF,hkab⟩:
    ∃ ka∈fibre,∃ kb∈fibre,ka< kb:=by
   rcases lt_or_gt_of_ne hkne with hlt | hgt
   ·exact ⟨k₀,hk₀F,k₁,hk₁F,hlt⟩
   ·exact ⟨k₁,hk₁F,k₀,hk₀F,hgt⟩
  have hka:=Finset.mem_filter.mp (show ka∈
   (bv W Z0).filter fun k=> ak W k=p from hkaF)
  have hkb:=Finset.mem_filter.mp (show kb∈
   (bv W Z0).filter fun k=> ak W k=p from hkbF)
  let x₀:=c4 W p ka
  let r₀:=ey W p ka
  let x₁:=c4 W p kb
  let r₁:=ey W p kb
  have hsa:=dS W Z0 ka hka.1
  have hsb:=dS W Z0 kb hkb.1
  have hindex:ka-W.s< kb-W.s:=by omega
  have hx01:x₀< x₁:=by
   dsimp [x₀,x₁,c4]
   have henum:(W.ag.a (ka-W.s):ℤ)<
     W.ag.a (kb-W.s):=by
    exact_mod_cast W.ag.b8 hindex
   linarith
  let raw:ac:=
   {A:=x₀
    C:=r₀
    H:=x₁-x₀
    K:=r₁-r₀
    gD:=sub_pos.mpr hx01}
  let line:ac:=
   {A:=x₀
    C:=r₀
    H:=(raw.aq.H:ℤ)
    K:=raw.aq.K
    gD:=by exact_mod_cast raw.aq.gD}
  have ch:Int.gcd line.H line.K=1:=by
   simpa [line,Int.gcd_def] using raw.aq.m0
  have pointBounds:∀ k∈fibre,
    0<=c4 W p k/\
    c4 W p k<=(Cx:ℤ)*W.X/\
    0<=ey W p k/\
    ey W p k<=(Cr:ℤ)*W.X:=by
   intro k hkF
   have hk:=Finset.mem_filter.mp (show k∈
    (bv W Z0).filter fun j=> ak W j=p from hkF)
   have hxnonneg:0<=c4 W p k:=by
    unfold c4
    positivity
   have hxNat:=nM W Z0 p bR
    (by simpa only [hden] using hglobal) k hk.1 hk.2
   have hxle:c4 W p k<=(Cx:ℤ)*W.X:=by
    change W.ag.a (k-W.s)+p.span<=Cx*W.X at hxNat
    unfold c4
    exact_mod_cast hxNat
   have hr:=m5 W p Cx k hxnonneg hxle
   refine ⟨hxnonneg,hxle,hr.1,?_⟩
   dsimp [Cr]
   rw [←hden]
   simpa only [mul_assoc] using hr.2
  have hMlarge:D*W.X^2< 2^p.span:=by
   have hpPow:2^(2*W.L+Cline)< 2^p.span:=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).2 hpLong
   have hfactor:2^(2*W.L+Cline)=W.X^2*2^Cline:=by
    rw [pow_add,aa.X,a4]
    congr 1
    rw [←pow_mul]
    congr 1
    omega
   calc
    D*W.X^2< 2^Cline*W.X^2:=
     Nat.mul_lt_mul_of_pos_right hCline (pow_pos hXposNat 2)
    _=W.X^2*2^Cline:=Nat.mul_comm _ _
    _=2^(2*W.L+Cline):=hfactor.symm
    _< 2^p.span:=hpPow
  have hline:cD W Z0 p line:=by
   intro k hk hpk
   have hkF:k∈fibre:=by
    change k∈(bv W Z0).filter fun j=>
     ak W j=p
    rw [Finset.mem_filter]
    exact ⟨hk,hpk⟩
   let x:=c4 W p k
   let r:=ey W p k
   let z₁:ℤ × ℤ:=(x₁-x₀,r₁-r₀)
   let z:ℤ × ℤ:=(x-x₀,r-r₀)
   have hz₁:=f8 W Z0 p ka kb
    hka.1 hkb.1 hka.2 hkb.2
   have hzk:=f8 W Z0 p ka k
    hka.1 hk hka.2 hpk
   have hb₀:=pointBounds ka hkaF
   have hb₁:=pointBounds kb hkbF
   have hbk:=pointBounds k hkF
   have hdetBoundInt:=mH
    ((Cx:ℤ)*W.X) ((Cr:ℤ)*W.X)
    (by positivity) (by positivity)
    x₀ r₀ x₁ r₁ x r
    hb₀.1 hb₀.2.1 hb₁.1 hb₁.2.1 hbk.1 hbk.2.1
    hb₀.2.2.1 hb₀.2.2.2 hb₁.2.2.1 hb₁.2.2.2
    hbk.2.2.1 hbk.2.2.2
   have hdetBoundNat:|mc z₁ z|<=D*W.X^2:=by
    have hright:
      2*((Cx:ℤ)*W.X)*((Cr:ℤ)*W.X)=
       ((D*W.X^2:ℕ):ℤ):=by
     dsimp [D]
     ring
    rw [hright] at hdetBoundInt
    exact_mod_cast hdetBoundInt
   have hdet:mc z₁ z=0:=
    jz
     ((W.ar.eta.den:ℤ)*c1 p)
     (2^p.span) (D*W.X^2) Nat.one_le_two_pow hMlarge
     z₁ z (by simpa [z₁,x₀,r₀,x₁,r₁] using hz₁)
     (by simpa [z,x,r,x₀,r₀] using hzk) hdetBoundNat
   have hrawDirection:
     raw.H*(r-raw.C)=raw.K*(x-raw.A):=by
    dsimp [z₁,z,raw] at hdet ⊢
    simp only [mc] at hdet
    linarith
   have hdne:(raw.bu:ℤ)≠0:=by
    exact_mod_cast raw.eQ.ne'
   have hHfactor:raw.a3*
     (raw.bu:ℤ)=raw.H:=
    Int.ediv_mul_cancel (Int.gcd_dvd_left raw.H raw.K)
   have hKfactor:raw.co*
     (raw.bu:ℤ)=raw.K:=
    Int.ediv_mul_cancel (Int.gcd_dvd_right raw.H raw.K)
   have hprimitiveDirection:
     line.H*(r-line.C)=line.K*(x-line.A):=by
    dsimp [line]
    rw [raw.c5]
    change raw.a3*(r-r₀)=
     raw.co*(x-x₀)
    apply mul_right_cancel₀ hdne
    calc
     (raw.a3*(r-r₀))*
       (raw.bu:ℤ)=raw.H*(r-r₀):=by
        rw [←hHfactor]
        ring
     _=raw.K*(x-x₀):=hrawDirection
     _=(raw.co*(x-x₀))*
       (raw.bu:ℤ):=by
        rw [←hKfactor]
        ring
   have hcontains:=line.iC
    ch x r hprimitiveDirection
   simpa [x,r,c4,ey] using hcontains
  let param:{k//k∈fibre}->ℤ:=fun k=>
   Classical.choose (hline k.1 (Finset.mem_filter.mp k.2).1
    (Finset.mem_filter.mp k.2).2)
  have hparamSpec (k:{k//k∈fibre}):
    c4 W p k.1=line.A+line.H*param k/\
    ey W p k.1=line.C+line.K*param k:=
   Classical.choose_spec (hline k.1 (Finset.mem_filter.mp k.2).1
    (Finset.mem_filter.mp k.2).2)
  have hparamInjective:Function.Injective param:=by
   intro a b hab
   have hxa:=(hparamSpec a).1
   have hxb:=(hparamSpec b).1
   rw [hab] at hxa
   have hxEq:c4 W p a.1=c4 W p b.1:=
    hxa.trans hxb.symm
   have haData:=Finset.mem_filter.mp a.2
   have hbData:=Finset.mem_filter.mp b.2
   have hsa':=dS W Z0 a.1 haData.1
   have hsb':=dS W Z0 b.1 hbData.1
   have hind:a.1-W.s=b.1-W.s:=by
    apply W.ag.b8.injective
    have:W.ag.a (a.1-W.s)+p.span=
      W.ag.a (b.1-W.s)+p.span:=by
     unfold c4 at hxEq
     exact_mod_cast hxEq
    exact Nat.add_right_cancel this
   apply Subtype.ext
   omega
  let params:Finset ℤ:=fibre.attach.image param
  have hparamsCard:params.card=fibre.card:=by
   dsimp [params]
   rw [Finset.card_image_of_injective _ hparamInjective]
   simp
  let Bx:ℤ:=(Cx:ℤ)*W.X
  let C:ℤ:=Bx-line.A
  let J:ℤ:=-line.H
  have hJ:J< 0:=by dsimp [J];exact neg_lt_zero.mpr line.gD
  have hBx:0<=Bx:=by dsimp [Bx];positivity
  have hparamBound:∀ t∈(params:Set ℤ),
    0<=C+J*t/\C+J*t<=Bx:=by
   intro t ht
   rw [Finset.mem_coe] at ht
   change t∈fibre.attach.image param at ht
   rw [Finset.mem_image] at ht
   rcases ht with ⟨k,hk,rfl⟩
   have hkF:k.1∈fibre:=k.2
   have hb:=pointBounds k.1 hkF
   have hx:=(hparamSpec k).1
   dsimp [C,J]
   constructor<;> linarith
  have hcount:=ir
   (params:Set ℤ) C J Bx hJ hBx hparamBound
  have hcountReal:(fibre.card:ℝ)<=
    1+(Bx:ℝ)/(line.H:ℝ):=by
   rw [←hparamsCard]
   simpa [J] using hcount.2
  have hcardReal:(2:ℝ)<=fibre.card:=by exact_mod_cast hcardTwo
  have hHreal:(0:ℝ)< line.H:=by exact_mod_cast line.gD
  have hspacing:((fibre.card:ℝ)-1)*line.H<=Bx:=by
   have hmul:=mul_le_mul_of_nonneg_right hcountReal hHreal.le
   field_simp at hmul
   nlinarith
  have hfreqTwice:aD W<=
    2*((fibre.card:ℝ)-1):=by
   calc
    aD W<=fibre.card:=hfreqCard
    _<=2*((fibre.card:ℝ)-1):=by linarith
  have hHfreq:(line.H:ℝ)*aD W<=
    2*(Cx:ℝ)*W.X:=by
   have hmul:=mul_le_mul_of_nonneg_left hfreqTwice hHreal.le
   have hBxCast:(Bx:ℝ)=(Cx:ℝ)*W.X:=by
    dsimp [Bx]
    push_cast
    ring
   rw [hBxCast] at hspacing
   nlinarith
  have hClockCx:2*(Cx:ℝ)<=Clock:=by
   dsimp [Clock]
   norm_num
  have hbound:(line.H:ℝ)<=
    Clock*W.X/aD W:=by
   rw [le_div_iff₀ hfreqPos]
   calc
    (line.H:ℝ)*aD W<=
      2*(Cx:ℝ)*W.X:=hHfreq
    _<=Clock*W.X:=by gcongr
  exact ⟨line,hline,ch,hbound⟩
theorem lB (μ:ℝ) (hμ:μ∈Set.Ioo (0:ℝ) 1):
  Set.Subsingleton {g:ℕ | 1<=g/\(2:ℝ)^g*μ-1∈Set.Ioo (0:ℝ) 1}:=by
 rintro g ⟨hg,hgI⟩ h ⟨hh,hhI⟩
 by_contra hne
 rcases lt_or_gt_of_ne hne with hlt | hgt
 ·have hsucc:g+1<=h:=Nat.succ_le_iff.mpr hlt
  have hpow:(2:ℝ)^(g+1)<=(2:ℝ)^h:=
   pow_le_pow_right₀ (by norm_num) hsucc
  rw [pow_succ] at hpow
  have hmul:=mul_le_mul_of_nonneg_right hpow hμ.1.le
  nlinarith [hgI.1,hhI.2]
 ·have hsucc:h+1<=g:=Nat.succ_le_iff.mpr hgt
  have hpow:(2:ℝ)^(h+1)<=(2:ℝ)^g:=
   pow_le_pow_right₀ (by norm_num) hsucc
  rw [pow_succ] at hpow
  have hmul:=mul_le_mul_of_nonneg_right hpow hμ.1.le
  nlinarith [hhI.1,hgI.2]
theorem ol (Q g:ℕ) (line:ac):
  (line.ay Q g).l6 ∣ line.H.natAbs:=by
 exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left line.H.natAbs
  (line.ay Q g).K.natAbs)
def eO (Q:ℕ) (line:ac) (bz:al):Prop:=
 bz=[]\/
  (∀ r< bz.length,∃ state:ac,
   aZ Q line (bz.take r) state/\
    ao (state.aL Q)∈
     ({bJ.boundaryZero,bJ.boundaryOne}:Set bJ))/\
  ∃ cE:ac,
   aZ Q line bz cE/\
    ao (cE.aL Q)=.exterior
theorem kn (Q m L bR:ℕ) (line:ac)
  (bz:al) (htrans:eO Q line bz)
  (hlen:bz.length<=m)
  (hgap:∀ g∈bz,g<=L+bR):
  bz.span<=m+2*(L+bR):=by
 have trajectory_nil_eq (start cE:ac)
   (h:aZ Q start [] cE):cE=start:=by
  cases h
  rfl
 have trajectory_cons_iff (start cE:ac) (g:ℕ) (gs:al):
   aZ Q start (g::gs) cE↔
    aZ Q (start.ay Q g) gs cE:=by
  constructor
  ·intro h
   cases h with
   | cons _ next _ _ _ hnext c9=>
     subst next
     exact c9
  ·intro h
   exact aZ.cons start (start.ay Q g) cE g gs rfl h
 have boundary_slope (μ:ℚ)
   (hμ:ao μ∈
    ({bJ.boundaryZero,bJ.boundaryOne}:Set bJ)):
   μ=0\/μ=1:=by
  by_cases hzero:μ=0
  ·exact Or.inl hzero
  by_cases hone:μ=1
  ·exact Or.inr hone
  simp [ao,hzero,hone] at hμ
  split at hμ<;> simp_all
 have bE (hQ:0< Q) (start:ac) (g:ℕ):
   (start.ay Q g).aL Q=
    (2:ℚ)^g*start.aL Q-1:=by
  have hQ0:(Q:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt hQ)
  have hH0:(start.H:ℚ)≠0:=by
   exact_mod_cast (ne_of_gt start.gD)
  simp only [ac.aL,ac.ay]
  push_cast
  field_simp [hQ0,hH0]
 have boundary_gap_le_one (hQ:0< Q) (start:ac) (g:ℕ)
   (hstart:ao (start.aL Q)∈
    ({bJ.boundaryZero,bJ.boundaryOne}:Set bJ))
   (hnext:ao ((start.ay Q g).aL Q)∈
    ({bJ.boundaryZero,bJ.boundaryOne}:Set bJ)):
   g<=1:=by
  rcases boundary_slope (start.aL Q) hstart with hzero | hone
  ·rcases boundary_slope ((start.ay Q g).aL Q) hnext with hnextzero | hnextone
   ·rw [bE hQ start g,hzero] at hnextzero
    norm_num at hnextzero
   ·rw [bE hQ start g,hzero] at hnextone
    norm_num at hnextone
  ·rcases boundary_slope ((start.ay Q g).aL Q) hnext with hnextzero | hnextone
   ·by_contra hg
    have hg2:2<=g:=by omega
    have hpow:(2:ℚ)^2<=(2:ℚ)^g:=
     pow_le_pow_right₀ (by norm_num) hg2
    rw [bE hQ start g,hone] at hnextzero
    norm_num at hnextzero
    nlinarith
   ·by_contra hg
    have hg2:2<=g:=by omega
    have hpow:(2:ℚ)^2<=(2:ℚ)^g:=
     pow_le_pow_right₀ (by norm_num) hg2
    rw [bE hQ start g,hone] at hnextone
    norm_num at hnextone
    nlinarith
 have span_bound:∀ (start:ac) (aU:al),
   eO Q start aU->
   (∀ g∈aU,g<=L+bR)->
   aU.span<=aU.length+(L+bR):=by
  intro start aU
  induction aU generalizing start with
  | nil=> simp [al.span]
  | cons g gs ih=>
    intro htransition dd
    rcases htransition with hempty | ⟨hboundary,hfinish⟩
    ·simp at hempty
    ·by_cases hgs:gs=[]
     ·subst gs
      have hg:=dd g (by simp)
      simp only [al.span,List.sum_cons,List.sum_nil,List.length_cons,
       List.length_nil]
      omega
     ·have hQ:0< Q:=by
       by_contra hnot
       have hQzero:Q=0:=Nat.eq_zero_of_not_pos hnot
       subst Q
       rcases hfinish with ⟨cE,_htrajectory,hexterior⟩
       simp [ac.aL,ao] at hexterior
      rcases hboundary 0 (by simp) with ⟨initial,hinitial,hinitialBoundary⟩
      have hinitial_eq:initial=start:=by
       apply trajectory_nil_eq start initial
       simpa using hinitial
      subst initial
      have hgsLength:0< gs.length:=List.length_pos_iff.mpr hgs
      rcases hboundary 1 (by simp;omega) with ⟨next,hnext,hnextBoundary⟩
      have hnextTail:
        aZ Q (start.ay Q g) [] next:=
       (trajectory_cons_iff start next g []).mp (by simpa using hnext)
      have hnext_eq:next=start.ay Q g:=
       trajectory_nil_eq (start.ay Q g) next hnextTail
      subst next
      have hg:g<=1:=
       boundary_gap_le_one hQ start g hinitialBoundary hnextBoundary
      have htailTransition:
        eO Q (start.ay Q g) gs:=by
       right
       constructor
       ·intro r hr
        rcases hboundary (r+1) (by simp;omega) with
         ⟨state,hstate,hstateBoundary⟩
        refine ⟨state,?_,hstateBoundary⟩
        apply (trajectory_cons_iff start state g (gs.take r)).mp
        simpa [List.take_succ_cons] using hstate
       ·rcases hfinish with ⟨cE,dC,hexterior⟩
        exact ⟨cE,
         (trajectory_cons_iff start cE g gs).mp dC,
         hexterior⟩
      have htailGap:∀ x∈gs,x<=L+bR:=by
       intro x hx
       exact dd x (by simp [hx])
      have c9:=ih (start.ay Q g) htailTransition htailGap
      have htail':gs.sum<=gs.length+(L+bR):=by
       simpa only [al.span] using c9
      simp only [al.span,List.sum_cons,List.length_cons]
      omega
 have hspan:=span_bound line bz htrans hgap
 have hscale:L+bR<=2*(L+bR):=by omega
 omega
private theorem ff (μ:ℚ):
  ao μ∈
    ({bJ.boundaryZero,bJ.boundaryOne}:Set bJ)↔
   μ=0\/μ=1:=by
 constructor
 ·intro h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with h | h
  ·left
   unfold ao at h
   by_cases h0:μ=0
   ·exact h0
   rw [if_neg h0] at h
   split at h
   next h1=> simp_all
   next h1=>
    split at h<;> simp_all
  ·right
   unfold ao at h
   by_cases h0:μ=0
   ·simp [h0] at h
   rw [if_neg h0] at h
   by_cases h1:μ=1
   ·exact h1
   rw [if_neg h1] at h
   split at h<;> simp_all
 ·rintro (rfl | rfl)<;> simp [ao]
private theorem jw (Q g:ℕ) (hQ:0< Q)
  (hg:1<=g) (line:ac)
  (hline:ao (line.aL Q)∈
   ({bJ.boundaryZero,bJ.boundaryOne}:Set bJ))
  (hnext:ao ((line.ay Q g).aL Q)≠.exterior):
  ao ((line.ay Q g).aL Q)∈
   ({bJ.boundaryZero,bJ.boundaryOne}:Set bJ):=by
 rcases (ff _).mp hline with hzero | hone
 ·have hslope:(line.ay Q g).aL Q=-1:=by
   rw [ac.bE Q hQ,hzero]
   ring
  exfalso
  apply hnext
  rw [hslope,fp]
  exact Or.inl (by norm_num)
 ·by_cases hg1:g=1
  ·subst g
   apply (ff _).2
   right
   rw [ac.bE Q hQ,hone]
   norm_num
  ·have hg2:2<=g:=by omega
   have hpow:(4:ℚ)<=(2:ℚ)^g:=by
    have hpow':=pow_le_pow_right₀ (by norm_num:(1:ℚ)<=2) hg2
    norm_num at hpow' ⊢
    exact hpow'
   exfalso
   apply hnext
   rw [ac.bE Q hQ,hone,
    fp]
   right
   nlinarith
private theorem gB (Q:ℕ) (hQ:0< Q):
  ∀ (line:ac) (aU:al),
   aU.cb->
   ao (line.aL Q)∈
    ({bJ.boundaryZero,bJ.boundaryOne}:Set bJ)->
   (∀ r< aU.length,
    ao ((line.ah Q (aU.take r)).aL Q)≠.exterior)->
   ∀ r< aU.length,
    ao ((line.ah Q (aU.take r)).aL Q)∈
     ({bJ.boundaryZero,bJ.boundaryOne}:Set bJ):=by
 intro line aU
 induction aU generalizing line with
 | nil=> simp
 | cons g gs ih=>
   intro hpos hline hbefore r hr
   cases r with
   | zero=> simpa only [List.take_zero,ac.ah] using hline
   | succ r=>
     have hrTail:r< gs.length:=by simpa using hr
     have hgsNonempty:gs≠[]:=List.ne_nil_of_length_pos
      (lt_of_le_of_lt (Nat.zero_le r) hrTail)
     have hg:1<=g:=hpos g (by simp)
     have hnextNon:
       ao ((line.ay Q g).aL Q)≠.exterior:=by
      have:=hbefore 1 (by
       simp only [List.length_cons,lt_add_iff_pos_left]
       exact List.length_pos_iff.mpr hgsNonempty)
      simpa only [List.take_succ_cons,List.take_zero,
       ac.ah] using this
     have hnextBoundary:=jw Q g hQ hg
      line hline hnextNon
     have htailPos:al.cb gs:=by
      intro x hx
      exact hpos x (by simp [hx])
     have htailBefore:∀ q< gs.length,
       ao
        (((line.ay Q g).ah Q (gs.take q)).aL Q)≠
         .exterior:=by
      intro q hq
      have:=hbefore (q+1) (by simpa using Nat.succ_lt_succ hq)
      simpa only [List.take_succ_cons,ac.ah] using this
     simpa only [List.take_succ_cons,ac.ah] using
      ih (line.ay Q g) htailPos hnextBoundary htailBefore r hrTail
private theorem m1 (aU:al) (r:ℕ):
  (aU.take r).IsPrefix aU:=by
 exact ⟨aU.drop r,List.take_append_drop r aU⟩
private theorem lO (Q:ℕ) (line:ac)
  (aU:al) (hnot:¬ aO Q line aU):
  ∃ j ≤ aU.length,
   ao ((line.ah Q (aU.take j)).aL Q)≠.interior/\
   ∀ r< j,
    ao ((line.ah Q (aU.take r)).aL Q)=.interior:=by
 have hexists:∃ j:ℕ,j<=aU.length/\
   ao ((line.ah Q (aU.take j)).aL Q)≠.interior:=by
  by_contra hnone
  apply hnot
  intro r hr
  refine ⟨line.ah Q (aU.take r),
   (aP Q line _ _).2 rfl,?_⟩
  by_contra hregion
  exact hnone ⟨r,hr,hregion⟩
 let j:=Nat.find hexists
 have hj:=Nat.find_spec hexists
 refine ⟨j,hj.1,hj.2,?_⟩
 intro r hr
 by_contra hregion
 exact (Nat.find_min hexists hr) ⟨le_trans (Nat.le_of_lt hr) hj.1,hregion⟩
private theorem ec
  (Q:ℕ) (hQ:0< Q) (line:ac) (aU:al)
  (hpos:aU.cb)
  (hline:ao (line.aL Q)∈
   ({bJ.boundaryZero,bJ.boundaryOne}:Set bJ))
  (hbefore:∀ r< aU.length,
   ao ((line.ah Q (aU.take r)).aL Q)≠.exterior)
  (hfinal:ao ((line.ah Q aU).aL Q)=.exterior):
  eO Q line aU:=by
 by_cases hnil:aU=[]
 ·exact Or.inl hnil
 right
 constructor
 ·intro r hr
  refine ⟨line.ah Q (aU.take r),
   (aP Q line _ _).2 rfl,?_⟩
  exact gB Q hQ line aU hpos hline hbefore r hr
 ·refine ⟨line.ah Q aU,
   (aP Q line _ _).2 rfl,hfinal⟩
private theorem i7
  (Q:ℕ) (hQ:0< Q) (line:ac) (aU:al)
  (hpos:aU.cb)
  (hline:ao (line.aL Q)∈
   ({bJ.boundaryZero,bJ.boundaryOne}:Set bJ))
  (hnone:∀ r ≤ aU.length,
   ao ((line.ah Q (aU.take r)).aL Q)≠.exterior):
  ∃ fO:ℕ,1<=fO/\fO<=2/\
   eO Q line (aU++[fO]):=by
 have hproperDummy:∀ r< (aU++[1]).length,
   ao ((line.ah Q ((aU++[1]).take r)).aL Q)≠
    .exterior:=by
  intro r hr
  have hrle:r<=aU.length:=by simpa using hr
  rw [List.take_append_of_le_length hrle]
  exact hnone r hrle
 have hposDummy:(aU++[1]).cb:=by
  intro g hg
  simp only [List.mem_append,List.mem_singleton] at hg
  rcases hg with hg | rfl
  ·exact hpos g hg
  ·norm_num
 have hendBoundary:
   ao ((line.ah Q aU).aL Q)∈
    ({bJ.boundaryZero,bJ.boundaryOne}:Set bJ):=by
  have h:=gB Q hQ line (aU++[1])
   hposDummy hline hproperDummy aU.length (by simp)
  simpa [List.take_append_of_le_length (le_refl aU.length)] using h
 rcases (ff _).mp hendBoundary with hzero | hone
 ·refine ⟨1,by norm_num,by norm_num,?_⟩
  apply ec Q hQ line (aU++[1])
   hposDummy hline hproperDummy
  simp only [ac.cO,ac.ah]
  rw [ac.bE Q hQ,hzero]
  norm_num [ao]
 ·let extended:=aU++[2]
  have hproper:∀ r< extended.length,
    ao ((line.ah Q (extended.take r)).aL Q)≠
     .exterior:=by
   intro r hr
   have hrle:r<=aU.length:=by simpa [extended] using hr
   simp only [extended,List.take_append_of_le_length hrle]
   exact hnone r hrle
  have hposExtended:extended.cb:=by
   intro g hg
   simp only [extended,List.mem_append,List.mem_singleton] at hg
   rcases hg with hg | rfl
   ·exact hpos g hg
   ·norm_num
  refine ⟨2,by norm_num,by norm_num,?_⟩
  apply ec Q hQ line extended
   hposExtended hline hproper
  simp only [extended,ac.cO,ac.ah]
  rw [ac.bE Q hQ,hone]
  norm_num [ao]
theorem iL
  (Q:ℕ) (hQ:0< Q) (line:ac) (aU:al)
  (y:ℝ) (m cap:ℕ) (hy:0< y)
  (hpos:aU.cb) (hlen:aU.length<=m)
  (hcapTwo:2<=cap) (hcap:∀ g∈aU,g<=cap)
  (hremaining:y/2<=(aU.span:ℝ))
  (hno:∀ u:al,u.IsPrefix aU->
   aO Q line u->(u.span:ℝ)< y/8)
  (hloss:((m+1+3*cap:ℕ):ℝ)<=y/8):
  ∃ aJ aY:al,∃ exteriorLine:ac,
   aU=aJ++aY/\
   aZ Q line aJ exteriorLine/\
   (∀ r< aJ.length,∀ state:ac,
    aZ Q line (aJ.take r) state->
     ao (state.aL Q)≠.exterior)/\
   ao (exteriorLine.aL Q)=.exterior/\
   dT Q exteriorLine aY/\
   y/4<=(aY.span:ℝ):=by
 have hnotFull:¬ aO Q line aU:=by
  intro hfull
  have hshort:=hno aU ⟨[],by simp⟩ hfull
  linarith
 obtain ⟨j,hjlen,hjnon,hjbefore⟩:=
  lO Q line aU hnotFull
 let lineJ:=line.ah Q (aU.take j)
 have hprefixJ:(aU.take j).IsPrefix aU:=m1 aU j
 have hprefixJBound:(al.span (aU.take j):ℝ)< y/8+cap:=by
  cases j with
  | zero=>
    simp only [List.take_zero,al.span,List.sum_nil,Nat.cast_zero]
    positivity
  | succ i=>
    have hiLen:i< aU.length:=lt_of_lt_of_le (Nat.lt_succ_self i) hjlen
    have hint:aO Q line (aU.take i):=by
     intro r hr
     have hriLe:r<=i:=hr.trans (List.length_take_le i aU)
     have hri:r< i+1:=Nat.lt_succ_iff.mpr hriLe
     refine ⟨line.ah Q (aU.take r),?_,hjbefore r hri⟩
     have htake:(aU.take i).take r=aU.take r:=by
      rw [List.take_take,min_eq_left hriLe]
     simpa only [htake] using
      (aP Q line (aU.take r)
       (line.ah Q (aU.take r))).2 rfl
    have hshort:=hno (aU.take i) (m1 aU i) hint
    have hsum:=List.sum_take_succ aU i hiLen
    have helem:aU[i]<=cap:=hcap aU[i] (List.getElem_mem hiLen)
    have hsumReal:((aU.take (i+1)).sum:ℝ)=
      ((aU.take i).sum:ℝ)+aU[i]:=by exact_mod_cast hsum
    have helemReal:(aU[i]:ℝ)<=cap:=by exact_mod_cast helem
    change ((aU.take i).sum:ℝ)< y/8 at hshort
    change ((aU.take (i+1)).sum:ℝ)< y/8+cap
    linarith
 have hcapLoss:(cap:ℝ)<=y/8:=by
  have hnat:cap<=m+1+3*cap:=by omega
  exact (by exact_mod_cast hnat:(cap:ℝ)<=(m+1+3*cap:ℕ)).trans hloss
 by_cases hjExterior:ao (lineJ.aL Q)=.exterior
 ·refine ⟨aU.take j,aU.drop j,lineJ,?_,?_,?_,hjExterior,?_,?_⟩
  ·exact (List.take_append_drop j aU).symm
  ·exact (aP Q line _ _).2 rfl
  ·intro r hr state hstate
   have hrj:r< j:=by simpa [List.length_take,hjlen] using hr
   have htake:(aU.take j).take r=aU.take r:=by
    rw [List.take_take,min_eq_left (Nat.le_of_lt hrj)]
   have hstateEq:=
    (aP Q line _ state).1 hstate
   rw [htake] at hstateEq
   subst state
   rw [hjbefore r hrj]
   decide
  ·apply eT Q hQ lineJ (aU.drop j)
   ·intro g hg
    exact hpos g (List.mem_of_mem_drop hg)
   ·exact hjExterior
  ·have hsum:(aU.span:ℝ)=
     (al.span (aU.take j):ℝ)+
      (al.span (aU.drop j):ℝ):=by
    have:=congrArg (fun w:al=> (w.span:ℝ))
     (List.take_append_drop j aU)
    simpa only [al.span,List.sum_append,Nat.cast_add] using this.symm
   linarith
 ·have hjnon':ao (lineJ.aL Q)≠.interior:=by
   simpa only [lineJ] using hjnon
  have hjBoundary:ao (lineJ.aL Q)∈
    ({bJ.boundaryZero,bJ.boundaryOne}:Set bJ):=by
   cases hregion:ao (lineJ.aL Q) with
   | interior=> exact (hjnon' hregion).elim
   | boundaryZero=> simp
   | boundaryOne=> simp
   | exterior=> exact (hjExterior hregion).elim
  let tail:=aU.drop j
  have htailPos:al.cb tail:=by
   intro g hg
   exact hpos g (List.mem_of_mem_drop hg)
  have htailLen:tail.length<=m:=by
   have htailWord:tail.length<=aU.length:=by
    dsimp [tail]
    rw [List.length_drop]
    omega
   exact htailWord.trans hlen
  have htailCap:∀ g∈tail,g<=cap:=by
   intro g hg
   exact hcap g (List.mem_of_mem_drop hg)
  by_cases hexists:∃ t:ℕ,t<=tail.length/\
    ao ((lineJ.ah Q (tail.take t)).aL Q)=.exterior
  ·let t:=Nat.find hexists
   have ht:=Nat.find_spec hexists
   have htBefore:∀ r< t,
     ao ((lineJ.ah Q (tail.take r)).aL Q)≠
      .exterior:=by
    intro r hr hext
    exact (Nat.find_min hexists hr) ⟨le_trans (Nat.le_of_lt hr) ht.1,hext⟩
   let dA:=tail.take t
   let exteriorLine:=lineJ.ah Q dA
   have htransitionLen:dA.length<=m:=by
    dsimp [dA]
    rw [List.length_take_of_le ht.1]
    exact ht.1.trans htailLen
   have htransitionCap:∀ g∈dA,g<=cap:=by
    intro g hg
    exact htailCap g (List.mem_of_mem_take hg)
   have htransitionPos:al.cb dA:=by
    intro g hg
    exact htailPos g (List.mem_of_mem_take hg)
   have htransitionBoundary:eO Q lineJ dA:=by
    apply ec Q hQ lineJ dA
     htransitionPos hjBoundary
    ·intro r hr
     have htransitionLength:dA.length=t:=by
      dsimp [dA]
      exact List.length_take_of_le ht.1
     have hr':r< t:=by simpa only [htransitionLength] using hr
     have htake:dA.take r=tail.take r:=by
      simp [dA,List.take_take,min_eq_left (Nat.le_of_lt hr')]
     simpa only [htake] using htBefore r hr'
    ·simpa only [dA,exteriorLine] using ht.2
   have htransitionSpan:al.span dA<=m+2*cap:=by
    exact kn Q m cap 0 lineJ dA htransitionBoundary
     htransitionLen (by simpa using htransitionCap)
   let aJ:=aU.take (j+t)
   let aY:=aU.drop (j+t)
   have hjtLen:j+t<=aU.length:=by
    have htlen:t<=tail.length:=ht.1
    dsimp [tail] at htlen
    rw [List.length_drop] at htlen
    omega
   have hbeforeSplit:aJ=aU.take j++dA:=by
    dsimp [aJ,dA,tail]
    exact List.take_add
   have hbeforeBound:(al.span aJ:ℝ)< y/4:=by
    have htransitionSpanReal:(al.span dA:ℝ)<=m+2*cap:=by
     exact_mod_cast htransitionSpan
    have hbeforeSpan:(al.span aJ:ℝ)=
      (al.span (aU.take j):ℝ)+al.span dA:=by
     have hnat:al.span aJ=
       al.span (aU.take j)+al.span dA:=by
      change aJ.sum=(aU.take j).sum+dA.sum
      rw [hbeforeSplit,List.sum_append]
     exact_mod_cast hnat
    have hloss':((m:ℝ)+3*cap)<=y/8:=by
     have hnat:m+3*cap<=m+1+3*cap:=by omega
     have hcast:((m+3*cap:ℕ):ℝ)<=y/8:=
      (by exact_mod_cast hnat:
       ((m+3*cap:ℕ):ℝ)<=(m+1+3*cap:ℕ)).trans hloss
     simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hcast
    rw [hbeforeSpan]
    nlinarith
   refine ⟨aJ,aY,exteriorLine,?_,?_,?_,?_,?_,?_⟩
   ·exact (List.take_append_drop (j+t) aU).symm
   ·rw [aP]
    dsimp [exteriorLine]
    rw [hbeforeSplit,ac.cO]
   ·intro r hr state hstate
    have hrjt:r< j+t:=by
     simpa [aJ,List.length_take,hjtLen] using hr
    have htakeBefore:aJ.take r=aU.take r:=by
     dsimp [aJ]
     rw [List.take_take,min_eq_left (Nat.le_of_lt hrjt)]
    have hstateEq:=
     (aP Q line _ state).1 hstate
    rw [htakeBefore] at hstateEq
    subst state
    by_cases hrj:r< j
    ·rw [hjbefore r hrj]
     decide
    ·let q:=r-j
     have hrEq:r=j+q:=by dsimp [q];omega
     have hqt:q< t:=by dsimp [q];omega
     have hstateRewrite:
       line.ah Q (aU.take r)=
        lineJ.ah Q (tail.take q):=by
      rw [hrEq,List.take_add,ac.cO]
     rw [hstateRewrite]
     exact htBefore q hqt
   ·simpa only [exteriorLine,dA] using ht.2
   ·apply eT Q hQ exteriorLine aY
    ·intro g hg
     exact hpos g (List.mem_of_mem_drop hg)
    ·simpa only [exteriorLine,dA] using ht.2
   ·have hsum:(aU.span:ℝ)=
      (al.span aJ:ℝ)+(al.span aY:ℝ):=by
     have:=congrArg (fun w:al=> (w.span:ℝ))
      (List.take_append_drop (j+t) aU)
     simpa only [aJ,aY,al.span,List.sum_append,
      Nat.cast_add] using this.symm
    linarith
  ·have hnone:∀ t ≤ tail.length,
     ao ((lineJ.ah Q (tail.take t)).aL Q)≠
      .exterior:=by
    intro t ht hext
    exact hexists ⟨t,ht,hext⟩
   obtain ⟨fO,hexitPos,hexitTwo,hvirtual⟩:=
    i7 Q hQ lineJ tail htailPos hjBoundary hnone
   have hvirtualLen:(tail++[fO]).length<=m+1:=by
    simpa using Nat.add_le_add_right htailLen 1
   have hvirtualCap:∀ g∈tail++[fO],g<=cap:=by
    intro g hg
    simp only [List.mem_append,List.mem_singleton] at hg
    rcases hg with hg | rfl
    ·exact htailCap g hg
    ·exact hexitTwo.trans hcapTwo
   have hvirtualSpan:=kn Q (m+1) cap 0 lineJ
    (tail++[fO]) hvirtual hvirtualLen (by simpa using hvirtualCap)
   have htailSpan:al.span tail<=m+1+2*cap:=by
    have hsum:al.span (tail++[fO])=
      al.span tail+fO:=by
     simp [al.span]
    rw [hsum] at hvirtualSpan
    omega
   have hwordSum:(aU.span:ℝ)=
     (al.span (aU.take j):ℝ)+(al.span tail:ℝ):=by
    have:=congrArg (fun w:al=> (w.span:ℝ))
     (List.take_append_drop j aU)
    simpa only [tail,al.span,List.sum_append,Nat.cast_add] using this.symm
   have htailSpanReal:(al.span tail:ℝ)<=m+1+2*cap:=by
    exact_mod_cast htailSpan
   have hlossReal:(m:ℝ)+1+3*cap<=y/8:=by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
     using hloss
   rw [hwordSum] at hremaining
   nlinarith
private theorem kY (κ:ℝ) (hκ:0< κ)
  (bR:ℕ):
  ∃ Zloss:ℕ,∀ Z0:ℕ,Zloss<=Z0->
   ∀ᶠ L:ℕ in atTop,
    let m:=Nat.floor (κ*(L:ℝ))+1
    (((m+1+3*(L+bR+1):ℕ):ℝ)<=
     (m:ℝ)*Z0/8):=by
 let coeff:ℝ:=8*(2+3/κ)
 let Zloss:=Nat.ceil coeff
 refine ⟨Zloss,?_⟩
 intro Z0 hZ0
 let constant:ℕ:=1+3*(bR+1)
 let L0:ℕ:=Nat.ceil ((constant:ℝ)/κ)
 filter_upwards [eventually_ge_atTop L0] with L hL
 dsimp only
 let m:=Nat.floor (κ*(L:ℝ))+1
 have hκLnonneg:0<=κ*(L:ℝ):=
  mul_nonneg hκ.le (Nat.cast_nonneg L)
 have hmLower:κ*(L:ℝ)< (m:ℝ):=by
  dsimp [m]
  simpa only [Nat.cast_add,Nat.cast_one] using
   (Nat.lt_floor_add_one (κ*(L:ℝ)))
 have hconstantDiv:(constant:ℝ)/κ<=(L:ℝ):=by
  calc
   (constant:ℝ)/κ<=Nat.ceil ((constant:ℝ)/κ):=Nat.le_ceil _
   _=(L0:ℕ):=rfl
   _<=L:=by exact_mod_cast hL
 have hconstant:(constant:ℝ)<=κ*(L:ℝ):=by
  have:=(div_le_iff₀ hκ).mp hconstantDiv
  simpa [mul_comm] using this
 have hconstantM:(constant:ℝ)<=m:=hconstant.trans hmLower.le
 have hLover:(L:ℝ)< (m:ℝ)/κ:=by
  exact (lt_div_iff₀ hκ).2 (by simpa [mul_comm] using hmLower)
 have hcoeffZ:coeff<=(Z0:ℝ):=by
  calc
   coeff<=Nat.ceil coeff:=Nat.le_ceil coeff
   _=(Zloss:ℕ):=rfl
   _<=Z0:=by exact_mod_cast hZ0
 have hmPos:(0:ℝ)< m:=by positivity
 have hlossExpand:
   (((m+1+3*(L+bR+1):ℕ):ℝ))=
    (m:ℝ)+3*L+constant:=by
  dsimp [constant]
  push_cast
  ring
 rw [hlossExpand]
 have hbound:(m:ℝ)+3*L+constant<
   (2+3/κ)*m:=by
  have hthree:3*(L:ℝ)< (3/κ)*m:=by
   have:=mul_lt_mul_of_pos_left hLover (by norm_num:(0:ℝ)< 3)
   field_simp at this ⊢
   nlinarith
  nlinarith
 have hcoeffMul:8*((2+3/κ)*m)<=(Z0:ℝ)*m:=by
  have:=mul_le_mul_of_nonneg_right hcoeffZ hmPos.le
  simpa [coeff,mul_assoc,mul_comm,mul_left_comm] using this
 nlinarith
theorem n0 (ad:br)
  (gap:dF ad.Q):
  ∃ Zmin:ℕ,∀ Z0:ℕ,Zmin<=Z0->
   ∀ F:db,F.cW ad->
    ∀ᶠ L:ℕ in atTop,∀ e:az,
     e∈(F.aG L).dO Z0->
     cf (F.aG L) Z0
      (ak (F.aG L) e.1)->
     (bC (F.aG L) Z0 e\/
      ct (F.aG L) Z0 e)/\
     ¬ (bC (F.aG L) Z0 e/\
      ct (F.aG L) Z0 e):=by
 classical
 obtain ⟨Cline,Clock,hClock,hlocking⟩:=
  lh ad.Q ad.kH
 obtain ⟨CQ,hCQ,hfirst⟩:=gd ad
 obtain ⟨Zloss,hZloss⟩:=
  kY ad.aC.cd
   ad.aC.fr gap.bR
 let Zfirst:=Nat.ceil
  (2*ad.af.iv/ad.aC.cd)
 let Zmin:=max Zfirst Zloss
 refine ⟨Zmin,?_⟩
 intro Z0 hZ0 F hF
 have hZfirst:Zfirst<=Z0:=(le_max_left _ _).trans hZ0
 have hZlossBound:Zloss<=Z0:=(le_max_right _ _).trans hZ0
 have hdiff:0< ad.af.iv-2:=by
  linarith [ad.af.lf]
 let Lline:=Nat.ceil (((Cline:ℝ)+1)/
  (ad.af.iv-2))
 filter_upwards [hfirst Z0 (by simpa only [Zfirst] using hZfirst) F hF,
  cR ad gap F hF,
  hZloss Z0 hZlossBound,
  eventually_ge_atTop Lline,
  eventually_ge_atTop 1] with L hfirstL hgapL hlossL hLline hLone
 intro e he hfrequent
 let W:=F.aG L
 let p:=ak W e.1
 let suffix:=aE W e.1
 have hlevel:W.L=L:=F.du L
 have hstruct:W.af=ad.af:=
  (F.d9 L).trans hF.2.1
 have hentropy:W.aC=ad.aC:=
  (F.gO L).trans hF.2.2.1
 have hden:W.ar.eta.den=ad.Q:=by
  change (F.aG L).ar.eta.den=ad.Q
  rw [F.g6]
  exact hF.1
 have hWQpos:0< W.ar.eta.den:=by
  rw [hden]
  exact ad.kH
 have hfirstE:=hfirstL e he
 dsimp only at hfirstE
 have hpLower:ad.af.iv*(L:ℝ)< (p.span:ℝ):=by
  have hlower:=hfirstE.1
  change W.af.iv*(W.L:ℝ)< (p.span:ℝ) at hlower
  rw [hlevel,hstruct] at hlower
  exact hlower
 have hlineScale:(Cline:ℝ)<
   (ad.af.iv-2)*(L:ℝ):=by
  have hquot:((Cline:ℝ)+1)/
    (ad.af.iv-2)<=(L:ℝ):=by
   calc
    ((Cline:ℝ)+1)/(ad.af.iv-2)<=Lline:=
     Nat.le_ceil _
    _<=L:=by exact_mod_cast hLline
  have hmul:=(div_le_iff₀ hdiff).mp hquot
  nlinarith
 have hpLongReal:(2*L+Cline:ℕ)< (p.span:ℝ):=by
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith
 have hpLong:2*W.L+Cline< p.span:=by
  rw [hlevel]
  exact_mod_cast hpLongReal
 have heHigh:e.1∈bv W Z0:=by
  rw [bv,Finset.mem_filter]
  exact ⟨he.1.1,e.2,he.1.2,he.2⟩
 have hpSet:p∈bf W Z0:=by
  rw [bf,Finset.mem_image]
  exact ⟨e.1,heHigh,rfl⟩
 obtain ⟨line,hline,ch,hstep⟩:=
  hlocking W hden Z0 p hpSet hpLong hfrequent
 have hdisjoint:¬ (bC W Z0 e/\
   ct W Z0 e):=by
  rintro ⟨cp,hexterior⟩
  exact hexterior.2.2.1 cp
 by_cases cp:bC W Z0 e
 ·exact ⟨Or.inl cp,hdisjoint⟩
 ·have hmEq:W.m=
    Nat.floor (ad.aC.cd*(L:ℝ))+1:=by
   rw [aa.m]
   change (F.aG L).s+1=_
   rw [F.jY,hF.2.2.1]
  have hlossBase:
    (((W.m+1+3*(L+gap.bR+1):ℕ):ℝ)<=
     (W.m:ℝ)*Z0/8):=by
   simpa only [hmEq] using hlossL
  have hlarge:(W.m:ℝ)*(Z0:ℝ)< W.a2 e:=by
   simpa only [Set.mem_ofPred_eq,Nat.cast_mul] using he.2
  have hy:0< W.a2 e:=by
   have hnonneg:0<=(W.m:ℝ)*(Z0:ℝ):=by positivity
   exact hnonneg.trans_lt hlarge
  have hlossExcess:
    (((W.m+1+3*(L+gap.bR+1):ℕ):ℝ)<=
     W.a2 e/8):=by
   exact hlossBase.trans (by nlinarith)
  have hsuffixNat:W.a5 e.1=p.span+suffix.span:=by
   have hraw:(W.aI e.1).span=W.a5 e.1:=by
    unfold aa.aI aa.a5
    split<;> rfl
   rw [←hraw]
   simpa only [p,suffix] using lw W e.1
  have hsuffixEq:
    ((W.a5 e.1:ℝ)-(p.span:ℝ))=suffix.span:=by
   have hcast:(W.a5 e.1:ℝ)=
     (p.span:ℝ)+suffix.span:=by exact_mod_cast hsuffixNat
   linarith
  have hsuffixRemaining:W.a2 e/2<=(suffix.span:ℝ):=by
   rw [←hsuffixEq]
   simpa only [p] using hfirstE.2.2
  have hsuffixPos:suffix.cb:=dM W e.1
  have hsuffixLen:suffix.length<=W.m:=
   dz W e.1
  let cap:=L+gap.bR+1
  have hcapTwo:2<=cap:=by dsimp [cap];omega
  have hsuffixCap:∀ g∈suffix,g<=cap:=by
   intro g hg
   exact hgapL e.1 he.1.1 g (List.mem_of_mem_drop hg)
  have hnoLong:∀ u:al,u.IsPrefix suffix->
    aO W.ar.eta.den line u->
     (u.span:ℝ)< W.a2 e/8:=by
   intro u hu dC
   by_contra hnot
   apply cp
   refine ⟨he,hfrequent,line,u,?_,dC,le_of_not_gt hnot⟩
   refine ⟨hline,hu,?_⟩
   exact ⟨line.ah W.ar.eta.den u,
    (aP _ _ _ _).2 rfl⟩
  obtain ⟨aJ,aY,exteriorLine,hsplit,hbeforeTrajectory,
    hfirstExterior,hexteriorSlope,hexteriorTrajectory,hcontinuationSpan⟩:=
   iL W.ar.eta.den hWQpos line
    suffix (W.a2 e) W.m cap hy hsuffixPos hsuffixLen hcapTwo
    hsuffixCap hsuffixRemaining hnoLong (by simpa only [cap] using hlossExcess)
  have hactual:cK W Z0 e
    exteriorLine aY:=by
   refine ⟨line,exteriorLine.ah W.ar.eta.den aY,
    aJ,[],hline,?_,hbeforeTrajectory,hfirstExterior,
    hexteriorSlope,?_⟩
   ·simpa only [suffix,List.append_nil] using hsplit
   ·exact (aP _ _ _ _).2 rfl
  have hexteriorPair:ct W Z0 e:=by
   refine ⟨he,hfrequent,cp,exteriorLine,aY,
    hactual,hexteriorTrajectory,hcontinuationSpan⟩
  exact ⟨Or.inr hexteriorPair,hdisjoint⟩
end Erdos260
noncomputable section
open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal
namespace Erdos260
theorem ac.cA (Q:ℕ) (hQ:0< Q)
  (line:ac):
  line.aq.aL Q=line.aL Q:=by
 have hdpos:(0:ℤ)< (line.bu:ℤ):=by
  exact_mod_cast line.eQ
 have hdne:(line.bu:ℤ)≠0:=ne_of_gt hdpos
 have hHfactor:
   line.a3*(line.bu:ℤ)=line.H:=
  Int.ediv_mul_cancel (Int.gcd_dvd_left line.H line.K)
 have hKfactor:
   line.co*(line.bu:ℤ)=line.K:=
  Int.ediv_mul_cancel (Int.gcd_dvd_right line.H line.K)
 have hdneQ:((line.bu:ℤ):ℚ)≠0:=by
  exact_mod_cast hdne
 have hpneQ:(line.a3:ℚ)≠0:=by
  exact_mod_cast (ne_of_gt line.ee)
 rw [cV.aL,ac.aL]
 change ((line.co:ℤ):ℚ)/
   ((Q:ℚ)*(line.aq.H:ℚ))=
  (line.K:ℚ)/((Q:ℚ)*(line.H:ℚ))
 have hHcast:(line.aq.H:ℚ)=
   (line.a3:ℚ):=by
  exact_mod_cast line.c5
 rw [hHcast]
 have hHfactorQ:(line.a3:ℚ)*
   (line.bu:ℚ)=(line.H:ℚ):=by
  exact_mod_cast hHfactor
 have hKfactorQ:(line.co:ℚ)*
   (line.bu:ℚ)=(line.K:ℚ):=by
  exact_mod_cast hKfactor
 rw [←hHfactorQ,←hKfactorQ]
 field_simp [hpneQ,hdneQ]
 exact (mul_div_cancel_right₀ (line.co:ℚ) hdneQ).symm
theorem ac.g2 (Q g:ℕ)
  (line:ac):
  (line.ay Q g).aH=
   (2:ℤ)^g*line.aH-
    (2:ℤ)^g*line.K*g:=by
 simp only [ac.aH,ac.ay]
 ring
theorem ac.f1 (Q:ℕ)
  (u v:ac) (w:al) (hH:u.H=v.H) (hK:u.K=v.K):
  (u.ah Q w).aH-
    (v.ah Q w).aH=
   (2:ℤ)^w.span*
    (u.aH-v.aH):=by
 induction w generalizing u v with
 | nil=> simp [ac.ah,al.span]
 | cons g gs ih=>
   simp only [ac.ah]
   have hH':(u.ay Q g).H=(v.ay Q g).H:=by
    simpa [ac.ay] using hH
   have hK':(u.ay Q g).K=(v.ay Q g).K:=by
    simp only [ac.ay]
    rw [hH,hK]
   rw [ih (u.ay Q g) (v.ay Q g) hH' hK']
   rw [ac.g2,
    ac.g2]
   simp only [al.span,List.sum_cons,pow_add]
   rw [hK]
   ring
theorem ac.es
  (line:ac) (ch:Int.gcd line.H line.K=1)
  (x r:ℤ) (hcontains:line.aq.dm x r):
  line.dm x r:=by
 have hcanonicalH:(line.aq.H:ℤ)=line.H:=by
  rw [line.c5]
  simp [ac.a3,ac.bu,
   ch]
 have hcanonicalK:line.aq.K=line.K:=by
  simp [ac.aq,ac.co,
   ac.bu,ch]
 have hcanonicalIntercept:line.aq.mj=
   line.aH:=by
  simp [ac.aq,ac.bu,
   ch]
 rw [cV.dm,hcanonicalH,hcanonicalK,
  hcanonicalIntercept] at hcontains
 have hmul:line.H*(r-line.C)=line.K*(x-line.A):=by
  simp only [ac.aH] at hcontains
  linarith
 have hdvdMul:line.H ∣ line.K*(x-line.A):=by
  exact ⟨r-line.C,hmul.symm⟩
 have hdvd:line.H ∣ x-line.A:=
  Int.dvd_of_dvd_mul_right_of_gcd_one hdvdMul ch
 rcases hdvd with ⟨t,ht⟩
 refine ⟨t,?_,?_⟩
 ·linarith
 ·have hHne:line.H≠0:=ne_of_gt line.gD
  apply mul_left_cancel₀ hHne
  calc
   line.H*r=line.H*line.C+line.K*(x-line.A):=by
    linarith
   _=line.H*(line.C+line.K*t):=by
    rw [ht]
    ring
structure av where
 bD:ac
 bz:al
 mY:List ℚ
 q:ℕ
namespace av
def e5 (Q:ℕ) (line:ac) (bz:al):List ℚ:=
 (List.range (bz.length+1)).map fun r=>
  (line.ah Q (bz.take r)).aL Q
def Valid (Q:ℕ) (am:av):Prop:=
 0< Q/\am.bz.cb/\
  Int.gcd am.bD.H am.bD.K=1/\
  am.mY=e5 Q am.bD am.bz/\
  1< am.q/\Odd am.q/\
  ∀ μ∈am.mY,
   μ∈Set.Ioo (0:ℚ) 1/\μ.den=am.q/\Odd μ.num
def span (am:av):ℕ:=am.bz.span
def cS (am:av):ℕ:=am.bz.length
end av
structure aM where
 bK:ℕ
 bz:al
 deriving DecidableEq,Repr
namespace aM
def span (block:aM):ℕ:=block.bz.span
def gU (am:av) (block:aM):Prop:=
 block.bK+block.bz.length<=am.bz.length/\
  (am.bz.drop block.bK).take block.bz.length=block.bz
end aM
def a0:ℕ->List al->List aM
 | _,[]=> []
 | bK,bz::rest=>
   ⟨bK,bz⟩::a0 (bK+bz.length) rest
private def b3 (a6:al) (b0:ℕ):
  List al->List al
 | []=> []
 | block::rest=>
   if b0<=al.span (rest.flatten++a6) then
    block::b3 a6 b0 rest
   else []
private def dy (a6:al) (b0:ℕ):
  List al->List al
 | []=> []
 | block::rest=>
   if b0<=al.span (rest.flatten++a6) then
    dy a6 b0 rest
   else block::rest
def dw (am:av) (B:ℝ)
  (ell Z b0:ℕ):List aM:=
 let bn:=
  al.dH am.bz (Nat.ceil (B*ell))
 let dv:=
  b3 bn.a6 b0 bn.dk
 (a0 0 dv).filter fun block=>
  Z*block.bz.length<=4*block.span
private def fw (am:av) (B:ℝ)
  (ell Z b0:ℕ):List aM:=
 let bn:=
  al.dH am.bz (Nat.ceil (B*ell))
 (a0 0 bn.dk).filter fun block=>
  Z*block.bz.length<=4*block.span/\
   block.bK+block.bz.length<=am.bz.length/\
   b0<=
    al.span
     (am.bz.drop (block.bK+block.bz.length))
structure bM where
 D:ℕ
 Z:ℕ
 h:ℕ
 r:ℕ
 bz:al
 deriving DecidableEq
namespace bM
theorem ext {a b:bM} (hD:a.D=b.D) (hZ:a.Z=b.Z)
  (hh:a.h=b.h) (hr:a.r=b.r) (hg:a.bz=b.bz):a=b:=by
 cases a
 cases b
 simp_all
def Valid (σ:bM):Prop:=
 (∃ k:ℕ,σ.D=2^k)/\(∃ k:ℕ,σ.Z=2^k)/\
  σ.h=σ.bz.span/\σ.r=σ.bz.length/\σ.bz.cb
end bM
def cG (D Z:ℕ) (block:aM):bM where
 D:=D
 Z:=Z
 h:=block.span
 r:=block.bz.length
 bz:=block.bz
def aR (D Z:ℕ) (B:ℝ):Set bM:=
 {σ | σ.Valid/\σ.D=D/\σ.Z=Z/\
  B*Nat.ceil (Real.logb 2 (4*D))<=σ.h/\
  (σ.h:ℝ)<=(B+1)*Nat.ceil (Real.logb 2 (4*D))/\
  (σ.r:ℝ)<=4*σ.h/Z}
def l0 (am:av) (B:ℝ)
  (ell Z b0:ℕ) (blocks:List aM):Prop:=
 blocks=dw am B ell Z b0/\
  (∀ block∈blocks,aM.gU am block/\
   al.et (Nat.ceil (B*ell)) block.bz/\
   Z*block.bz.length<=4*block.span)/\
  am.span<=2*(blocks.map aM.span).sum
def aV (y:ℝ) (blocks:List aM)
  (block:aM):ℝ:=
 y*block.span/(blocks.map aM.span).sum
def kq (Q:ℕ) (line:ac)
  (σ:bM):Prop:=
 σ.D<=(line.aL Q).den/\(line.aL Q).den< 2*σ.D/\
  ∃ cE:ac,aZ Q line σ.bz cE
def fq (Q:ℕ) (line:cV)
  (σ:bM):Prop:=
 σ.D<=(line.aL Q).den/\(line.aL Q).den< 2*σ.D/\
  e6 σ.bz (line.aL Q:ℝ)∈Set.Ioo (0:ℝ) 1
structure aN where
 je:ac
 aJ:al
 am:av
namespace aN
def Valid (Q:ℕ) (W:aa) (Z0 k:ℕ)
  (data:aN):Prop:=
 W.s<=k/\k∈bv W Z0/\
  cf W Z0 (ak W k)/\
  cD W Z0 (ak W k) data.je/\
  data.am.Valid Q/\
  (∃ fj:al,
   aE W k=
    data.aJ++data.am.bz++fj)/\
  (data.je.ah Q data.aJ).aq=
   data.am.bD.aq
end aN
abbrev aW:=ℕ->Option aN
def cB (Q:ℕ) (W:aa) (Z0:ℕ)
  (aw:aW):Prop:=
 ∀ k data,aw k=some data->data.Valid Q W Z0 k
def bV (W:aa) (k:ℕ)
  (data:aN) (block:aM):ℕ:=
 (ak W k).length+data.aJ.length+block.bK
def ax (Q:ℕ) (data:aN)
  (block:aM):ac:=
 data.am.bD.ah Q
  (data.am.bz.take block.bK)
def cQ (W:aa) (k:ℕ)
  (data:aN) (block:aM):ℕ:=
 W.ag.a (k-W.s+bV W k data block)
def eB (W:aa) (aw:aW)
  (kb:ℕ × aM):Option (ℕ × ℕ):=
 (aw kb.1).map fun data=>
  (cQ W kb.1 data kb.2,
   bV W kb.1 data kb.2)
@[simp] theorem spatialSourceCode_of_selected (W:aa)
  (aw:aW) (k:ℕ) (block:aM)
  (data:aN) (hdata:aw k=some data):
  eB W aw (k,block)=
   some (cQ W k data block,
    bV W k data block):=by
 simp [eB,hdata]
def eg (X:ℕ) (line:ac):Set ℤ:=
 {t |-(X:ℤ)<=line.A+line.H*t/\
  line.A+line.H*t<=3*X}
def dQ (Q:ℕ) (W:aa) (k:ℕ)
  (data:aN) (block:aM) (t:ℤ):Prop:=
 let raw:=ax Q data block
 let x:=cQ W k data block
 (x:ℤ)=raw.A+raw.H*t/\
  bF W.ar x=raw.C+raw.K*t/\
  t∈eg W.X raw
theorem jr (Q:ℕ) (W:aa) (k:ℕ)
  (data:aN) (block:aM) (t:ℤ)
  (hparameter:dQ Q W k data block t):
  (ax Q data block).aq.dm
   (cQ W k data block:ℤ)
   (bF W.ar (cQ W k data block)):=by
 apply (ax Q data block).c7
 exact ⟨t,hparameter.1,hparameter.2.1⟩
theorem iK (Q:ℕ) (W:aa)
  (k:ℕ) (data:aN) (block:aM) (t:ℤ)
  (hparameter:dQ Q W k data block t):
  t∈eg W.X (ax Q data block):=
 hparameter.2.2
def lC (σ:bM):ℕ:=
 Nat.ceil (Real.logb 2 (4*σ.D))
def bw (W:aa) (bR:ℕ):ℕ:=
 3*W.L+2*bR
def b5 (data:aN)
  (block:aM):al:=
 data.am.bz.drop (block.bK+block.bz.length)
def cc (W:aa) (bR:ℕ)
  (data:aN) (block:aM):al:=
 (b5 data block).bQ (2*W.L+bR)
def aQ (Q:ℕ) (data:aN)
  (block:aM):ac:=
 (ax Q data block).ah Q block.bz
def ex (Q bR:ℕ) (B b4:ℝ)
  (W:aa) (Z0:ℕ)
  (aw:aW) (σ:bM)
  (k:ℕ) (data:aN) (block:aM)
  (line:cV):Prop:=
 aw k=some data/\
  data.Valid Q W Z0 k/\
  cf W Z0 (ak W k)/\
  block∈dw data.am B (lC σ) σ.Z
   (bw W bR)/\
  aM.gU data.am block/\
  bV W k data block< W.m/\
  σ∈aR σ.D σ.Z B/\
  0< σ.D/\
  cG σ.D σ.Z block=σ/\
  Int.gcd (ax Q data block).H
   (ax Q data block).K=1/\
  (ax Q data block).aq=line/\
  ((ax Q data block).aq.H:ℝ)<=
   b4*W.X/aD W/\
  kq Q (ax Q data block) σ/\
  fq Q line σ/\
  aZ Q (ax Q data block) block.bz
   (aQ Q data block)/\
  2*W.L+bR< (cc W bR data block).span/\
  (cc W bR data block).span<=
   bw W bR/\
  (cc W bR data block).cb/\
  aO Q (aQ Q data block)
   (cc W bR data block)
def ca (Q bR:ℕ) (B b4:ℝ) (W:aa)
  (Z0:ℕ) (aw:aW) (σ:bM)
  (kb:ℕ × aM):Prop:=
 ∃ data:aN,∃ t:ℤ,
  ex Q bR B b4 W Z0 aw σ
   kb.1 data kb.2
    (ax Q data kb.2).aq/\
  dQ Q W kb.1 data kb.2 t
def cx (Q bR:ℕ) (B b4:ℝ)
  (W:aa) (Z0:ℕ)
  (aw:aW) (σ:bM):
  Set (ℕ × aM):=
 {kb | ca Q bR B b4 W Z0 aw σ kb}
def g9 (Q bR:ℕ) (B b4:ℝ)
  (W:aa) (Z0:ℕ)
  (aw:aW) (σ:bM):
  Set cV:=
 {line | ∃ k:ℕ,∃ data:aN,∃ block:aM,
  ca Q bR B b4 W Z0 aw σ (k,block)/\
   aw k=some data/\
   (ax Q data block).aq=line}
theorem kU (Q bR:ℕ) (B b4:ℝ)
  (W:aa) (Z0:ℕ) (aw:aW)
  (σ:bM):
  Set.InjOn (eB W aw)
   (cx Q bR B b4 W Z0 aw σ):=by
 rintro ⟨k₁,block₁⟩ hsource₁ ⟨k₂,block₂⟩ hsource₂ hcode
 change ca Q bR B b4 W Z0 aw σ
  (k₁,block₁) at hsource₁
 change ca Q bR B b4 W Z0 aw σ
  (k₂,block₂) at hsource₂
 rcases hsource₁ with
  ⟨data₁,t₁,hreconstructed₁,_hparameter₁⟩
 rcases hsource₂ with
  ⟨data₂,t₂,hreconstructed₂,_hparameter₂⟩
 rcases hreconstructed₁ with
  ⟨hselected₁,hvalid₁,_hfrequent₁,_hblock₁,_hoccurs₁,
   _hoffsetBound₁,_hcandidate₁,_hD₁,hencoding₁,
   _hprimitive₁,_hline₁,_hstep₁,_hrealizes₁,_hgeometric₁,
   _hblockTrajectory₁,_hlower₁,_hupper₁,_hpositive₁,
   _hinterior₁⟩
 rcases hreconstructed₂ with
  ⟨hselected₂,hvalid₂,_hfrequent₂,_hblock₂,_hoccurs₂,
   _hoffsetBound₂,_hcandidate₂,_hD₂,hencoding₂,
   _hprimitive₂,_hline₂,_hstep₂,_hrealizes₂,_hgeometric₂,
   _hblockTrajectory₂,_hlower₂,_hupper₂,_hpositive₂,
   _hinterior₂⟩
 rw [spatialSourceCode_of_selected W aw k₁ block₁ data₁ hselected₁,
  spatialSourceCode_of_selected W aw k₂ block₂ data₂ hselected₂] at hcode
 have hpair:=Option.some.inj hcode
 have hcoordinate:=congrArg Prod.fst hpair
 have hoffset:=congrArg Prod.snd hpair
 have hindex:
   k₁-W.s+bV W k₁ data₁ block₁=
    k₂-W.s+bV W k₂ data₂ block₂:=by
  apply W.ag.b8.injective
  simpa only [cQ] using hcoordinate
 have hanchor:k₁=k₂:=by
  have hs₁:W.s<=k₁:=hvalid₁.1
  have hs₂:W.s<=k₂:=hvalid₂.1
  omega
 subst k₂
 have hdata:data₁=data₂:=by
  rw [hselected₁] at hselected₂
  exact Option.some.inj hselected₂
 subst data₂
 have hblockOffset:block₁.bK=block₂.bK:=by
  simp only [bV] at hoffset
  omega
 have hblockGaps:block₁.bz=block₂.bz:=by
  have hencoding:
    cG σ.D σ.Z block₁=cG σ.D σ.Z block₂:=
   hencoding₁.trans hencoding₂.symm
  exact congrArg bM.bz hencoding
 have hblock:block₁=block₂:=by
  cases block₁
  cases block₂
  simp_all
 subst block₂
 rfl
theorem ep {S:Set ℕ}
  (e:bB S) (i r n:ℕ):
  aA e i (r+n)=
   aA e i r++aA e (i+r) n:=by
 induction r generalizing i with
 | zero=> simp [aA]
 | succ r ih=>
   rw [show r+1+n=(r+n)+1 by omega,
    eJ,eJ,ih]
   congr 1
   simp [Nat.add_comm,Nat.add_left_comm]
theorem fl
  (W:aa) (k:ℕ) (hsk:W.s<=k):
  W.aI k=
   aA W.ag (k-W.s) W.m:=by
 simp [aa.aI,hsk,aa.ly,
  d8,aA,aa.m]
theorem eR
  (W:aa) (Z0 k:ℕ) (hsk:W.s<=k)
  (hk:k∈bv W Z0):
  aE W k=
   aA W.ag
    (k-W.s+(ak W k).length)
    (W.m-(ak W k).length):=by
 let p:=ak W k
 have hpword:p=
   aA W.ag (k-W.s) p.length:=
  dc W Z0 k p hk rfl
 have hprefix:p.IsPrefix (W.aI k):=by
  exact al.bX _ _
 have hlen:p.length<=W.m:=
  hprefix.length_le.trans (ed W k)
 have hsplit:=ep W.ag
  (k-W.s) p.length (W.m-p.length)
 rw [Nat.add_sub_of_le hlen] at hsplit
 unfold aE
 rw [fl W k hsk,hsplit]
 rw [←hpword]
 simp [p]
theorem ck
  (W:aa) (Z0 k:ℕ) (hsk:W.s<=k)
  (hk:k∈bv W Z0) (aJ:al)
  (hbefore:aJ.IsPrefix (aE W k)):
  aJ=aA W.ag
   (k-W.s+(ak W k).length) aJ.length:=by
 let j:=k-W.s+(ak W k).length
 let n:=W.m-(ak W k).length
 have hactual:aE W k=
   aA W.ag j n:=by
  simpa [j,n] using
   eR W Z0 k hsk hk
 have hlen:aJ.length<=n:=by
  have:=hbefore.length_le
  rw [hactual] at this
  simpa [aA] using this
 have henumPrefix:
   (aA W.ag j aJ.length).IsPrefix
    (aE W k):=by
  rw [hactual]
  rw [show n=aJ.length+(n-aJ.length) by omega,
   ep]
  exact List.prefix_append _ _
 have hb:=List.prefix_iff_eq_take.mp hbefore
 have he:=List.prefix_iff_eq_take.mp henumPrefix
 have hlength:
   (aA W.ag j aJ.length).length=
    aJ.length:=by simp [aA]
 rw [hlength] at he
 exact hb.trans he.symm
theorem ac.kk (Q:ℕ)
  (R:bq) (hQ:R.eta.den=Q)
  (e:bB R.S) (line:ac) (i:ℕ)
  (hcontains:line.dm (e.a i) (bF R (e.a i))):
  (line.ay Q (a8 e i)).dm
   (e.a (i+1)) (bF R (e.a (i+1))):=by
 rcases hcontains with ⟨t,hx,hr⟩
 refine ⟨t,?_,?_⟩
 ·simp only [ac.ay]
  have hendpoint:e.a i+a8 e i=e.a (i+1):=by
   simp only [a8]
   exact Nat.add_sub_of_le (e.b8 (Nat.lt_succ_self i)).le
  have hendpointInt:
    (e.a (i+1):ℤ)=(e.a i:ℤ)+a8 e i:=by
   exact_mod_cast hendpoint.symm
  rw [hx] at hendpointInt
  linarith
 ·have hgap:=cX e i
  have hendpoint:e.a i+a8 e i=e.a (i+1):=by
   simp only [a8]
   exact Nat.add_sub_of_le (e.b8 (Nat.lt_succ_self i)).le
  rw [←hendpoint,
   fS R (e.a i) (a8 e i) hgap]
  simp only [ac.ay]
  rw [hQ,hr,hx]
  ring
theorem ac.j2 (Q:ℕ)
  (R:bq) (hQ:R.eta.den=Q)
  (e:bB R.S) (line:ac) (i:ℕ) (t:ℤ)
  (hx:(e.a i:ℤ)=line.A+line.H*t)
  (hr:bF R (e.a i)=line.C+line.K*t):
  (e.a (i+1):ℤ)=
    (line.ay Q (a8 e i)).A+
     (line.ay Q (a8 e i)).H*t/\
   bF R (e.a (i+1))=
    (line.ay Q (a8 e i)).C+
     (line.ay Q (a8 e i)).K*t:=by
 have hxExplicit:
   (e.a (i+1):ℤ)=
    (line.ay Q (a8 e i)).A+
     (line.ay Q (a8 e i)).H*t:=by
  simp only [ac.ay]
  have hendpoint:e.a i+a8 e i=e.a (i+1):=by
   simp only [a8]
   exact Nat.add_sub_of_le (e.b8 (Nat.lt_succ_self i)).le
  have hendpointInt:
    (e.a (i+1):ℤ)=(e.a i:ℤ)+a8 e i:=by
   exact_mod_cast hendpoint.symm
  rw [hx] at hendpointInt
  linarith
 refine ⟨hxExplicit,?_⟩
 have hgap:=cX e i
 have hendpoint:e.a i+a8 e i=e.a (i+1):=by
  simp only [a8]
  exact Nat.add_sub_of_le (e.b8 (Nat.lt_succ_self i)).le
 rw [←hendpoint,
  fS R (e.a i) (a8 e i) hgap]
 simp only [ac.ay]
 rw [hQ,hr,hx]
 ring
theorem ac.e2 (Q:ℕ)
  (R:bq) (hQ:R.eta.den=Q)
  (e:bB R.S) (line:ac) (i n:ℕ)
  (hcontains:line.dm (e.a i) (bF R (e.a i))):
  (line.ah Q (aA e i n)).dm
   (e.a (i+n)) (bF R (e.a (i+n))):=by
 induction n generalizing i line with
 | zero=> simpa [aA,ac.ah] using hcontains
 | succ n ih=>
   rw [eJ]
   simp only [ac.ah]
   simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    ih (i:=i+1) (line:=line.ay Q (a8 e i))
     (line.kk Q R hQ e i hcontains)
theorem ac.dN (Q:ℕ)
  (R:bq) (hQ:R.eta.den=Q)
  (e:bB R.S) (line:ac) (i n:ℕ) (t:ℤ)
  (hx:(e.a i:ℤ)=line.A+line.H*t)
  (hr:bF R (e.a i)=line.C+line.K*t):
  let cE:=line.ah Q (aA e i n)
  (e.a (i+n):ℤ)=cE.A+cE.H*t/\
   bF R (e.a (i+n))=cE.C+cE.K*t:=by
 induction n generalizing i line with
 | zero=> simpa [aA,ac.ah] using And.intro hx hr
 | succ n ih=>
   rw [eJ]
   simp only [ac.ah]
   obtain ⟨hxnext,hrnext⟩:=
    line.j2 Q R hQ e i t hx hr
   simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    ih (i:=i+1) (line:=line.ay Q (a8 e i))
     hxnext hrnext
theorem gc
  (Q:ℕ) (W:aa) (Z0 k:ℕ)
  (hden:W.ar.eta.den=Q) (hsk:W.s<=k)
  (hk:k∈bv W Z0) (line:ac)
  (hoccurrence:cD W Z0 (ak W k) line)
  (aJ:al)
  (hbefore:aJ.IsPrefix (aE W k)):
  (line.ah Q aJ).dm
   (W.ag.a
    (k-W.s+(ak W k).length+aJ.length))
   (bF W.ar (W.ag.a
    (k-W.s+(ak W k).length+aJ.length))):=by
 let i:=k-W.s
 let p:=ak W k
 let j:=i+p.length
 have hpword:p=aA W.ag i p.length:=by
  exact dc W Z0 k p hk rfl
 have hpspan:=fz W.ag i p.length
 rw [←hpword] at hpspan
 have hx:W.ag.a i+p.span=W.ag.a j:=by
  dsimp [j]
  have hmono:=W.ag.b8.monotone
   (show i<=i+p.length by omega)
  omega
 have hbase:line.dm (W.ag.a j)
   (bF W.ar (W.ag.a j)):=by
  rw [←hx]
  exact hoccurrence k hk rfl
 have hbeforeWord:aJ=
   aA W.ag j aJ.length:=by
  simpa [i,p,j] using
   ck
    W Z0 k hsk hk aJ hbefore
 rw [hbeforeWord]
 simpa [i,p,j,Nat.add_assoc,aA] using
  line.e2 Q W.ar hden
   W.ag j aJ.length hbase
theorem aN.fZ
  (Q:ℕ) (W:aa) (Z0 k:ℕ)
  (data:aN) (cu:data.Valid Q W Z0 k):
  data.am.bz=aA W.ag
   (k-W.s+(ak W k).length+data.aJ.length)
   data.am.bz.length:=by
 rcases cu.2.2.2.2.2.1 with ⟨fj,hactual⟩
 have hbeforePrefix:data.aJ.IsPrefix (aE W k):=by
  exact ⟨data.am.bz++fj,
   by simpa [List.append_assoc] using hactual.symm⟩
 have htotalPrefix:
   (data.aJ++data.am.bz).IsPrefix
    (aE W k):=by
  exact ⟨fj,hactual.symm⟩
 have hbefore:=
  ck W Z0 k
   cu.1 cu.2.1 data.aJ hbeforePrefix
 have htotal:=
  ck W Z0 k
   cu.1 cu.2.1 (data.aJ++data.am.bz) htotalPrefix
 have hsplit:=ep W.ag
  (k-W.s+(ak W k).length)
  data.aJ.length data.am.bz.length
 simp only [List.length_append] at htotal
 rw [hsplit,←hbefore] at htotal
 exact List.append_right_injective data.aJ htotal
def c6 (Q:ℕ) (line:ac):al->al
 | []=> []
 | g::gs=>
   if ao ((line.ay Q g).aL Q)=.interior then
    g::c6 Q (line.ay Q g) gs
   else []
theorem gz (Q:ℕ) (line:ac)
  (aU:al):
  (c6 Q line aU).IsPrefix aU:=by
 induction aU generalizing line with
 | nil=> simp [c6]
 | cons g gs ih=>
   simp only [c6]
   split_ifs
   ·rcases ih (line.ay Q g) with ⟨tail,c9⟩
    exact ⟨tail,by simpa using congrArg (List.cons g) c9⟩
   ·exact List.nil_prefix
theorem a7 (Q:ℕ)
  (line:ac) (aU:al):
  aO Q line aU↔
   ∀ r ≤ aU.length,
    ao ((line.ah Q (aU.take r)).aL Q)=
     .interior:=by
 constructor
 ·intro h r hr
  obtain ⟨state,dC,cp⟩:=h r hr
  have hstate:=
   (aP Q line _ _).mp dC
  subst state
  exact cp
 ·intro h r hr
  exact ⟨line.ah Q (aU.take r),
   (aP Q line _ _).mpr rfl,h r hr⟩
theorem ev (Q:ℕ) (line:ac)
  (g:ℕ) (aU:al):
  aO Q line (g::aU)↔
   ao (line.aL Q)=.interior/\
   ao ((line.ay Q g).aL Q)=.interior/\
   aO Q (line.ay Q g) aU:=by
 rw [a7,
  a7]
 constructor
 ·intro h
  refine ⟨?_,?_,?_⟩
  ·simpa [ac.ah] using h 0 (by simp)
  ·simpa [ac.ah] using h 1 (by simp)
  ·intro r hr
   have hall:=h (r+1) (by simp;omega)
   simpa [ac.cO,ac.ah] using hall
 ·rintro ⟨hzero,_hone,c9⟩ r hr
  cases r with
  | zero=> simpa [ac.ah] using hzero
  | succ r=>
    simpa [ac.cO,ac.ah] using
     c9 r (by simp at hr;omega)
theorem j4 (Q:ℕ) (line:ac)
  (aU:al) (hline:ao (line.aL Q)=.interior):
  aO Q line (c6 Q line aU):=by
 induction aU generalizing line with
 | nil=>
   rw [a7]
   simpa [c6,ac.ah] using hline
 | cons g gs ih=>
   simp only [c6]
   by_cases hnext:ao ((line.ay Q g).aL Q)=.interior
   ·rw [if_pos hnext,ev]
    exact ⟨hline,hnext,ih (line.ay Q g) hnext⟩
   ·rw [if_neg hnext,a7]
    simpa [ac.ah] using hline
theorem ki (Q:ℕ) (line:ac)
  (aU u:al) (hp:u.IsPrefix aU)
  (cp:aO Q line u):
  u.IsPrefix (c6 Q line aU):=by
 induction u generalizing line aU with
 | nil=> exact List.nil_prefix
 | cons g gs ih=>
   obtain ⟨tail,rfl⟩:=hp
   have hparts:=(ev Q line g gs).mp cp
   change (g::gs).IsPrefix
    (if ao ((line.ay Q g).aL Q)=.interior then
     g::c6 Q (line.ay Q g) (gs++tail)
    else [])
   rw [if_pos hparts.2.1]
   rcases ih (line.ay Q g) (gs++tail)
     (List.prefix_append gs tail) hparts.2.2 with ⟨rest,hrest⟩
   exact ⟨rest,by simpa using congrArg (List.cons g) hrest⟩
theorem eb (Q:ℕ) (line:ac)
  (u v:al):
  aO Q line (u++v)↔
   aO Q line u/\
    aO Q (line.ah Q u) v:=by
 induction u generalizing line with
 | nil=>
   simp only [List.nil_append,ac.ah]
   constructor
   ·intro h
    have hzero:=
     (a7 Q line v).mp h 0 (by simp)
    refine ⟨?_,h⟩
    rw [a7]
    simpa [ac.ah] using hzero
   ·exact fun h=> h.2
 | cons g gs ih=>
   simp only [List.cons_append]
   rw [ev,
    ev,ih]
   simp only [ac.ah]
   tauto
def ac.bW (line:ac):ac where
 A:=line.A
 C:=line.C
 H:=line.a3
 K:=line.co
 gD:=line.ee
theorem ac.g0 (line:ac):
  Int.gcd line.bW.H line.bW.K=1:=by
 change Int.gcd
  (line.H/(line.bu:ℤ))
  (line.K/(line.bu:ℤ))=1
 exact Int.gcd_div_gcd_div_gcd line.eQ
theorem ac.e3
  (line:ac):
  line.bW.aq=
   line.aq:=by
 have hdir:line.bW.bu=1:=
  line.g0
 rw [cV.mk.injEq]
 refine ⟨?_,?_,?_⟩
 ·change ((line.bW.H/
   (line.bW.bu:ℤ)).natAbs)=
    line.a3.natAbs
  rw [hdir]
  simp [ac.bW]
 ·change line.bW.K/
   (line.bW.bu:ℤ)=line.co
  rw [hdir]
  simp [ac.bW]
 ·change line.bW.aH/
   (line.bW.bu:ℤ)=
    line.aH/(line.bu:ℤ)
  rw [hdir]
  simp only [Nat.cast_one,Int.ediv_one]
  change line.a3*line.C-
    line.co*line.A=
   line.aH/(line.bu:ℤ)
  unfold ac.a3 ac.co
   ac.aH ac.bu
  have hHfactor:
    line.H/(Int.gcd line.H line.K:ℤ)*
      (Int.gcd line.H line.K:ℤ)=line.H:=
   Int.ediv_mul_cancel (Int.gcd_dvd_left line.H line.K)
  have hKfactor:
    line.K/(Int.gcd line.H line.K:ℤ)*
      (Int.gcd line.H line.K:ℤ)=line.K:=
   Int.ediv_mul_cancel (Int.gcd_dvd_right line.H line.K)
  have hdvd:(Int.gcd line.H line.K:ℤ) ∣
    line.H*line.C-line.K*line.A:=by
   exact dvd_sub
    (dvd_mul_of_dvd_left (Int.gcd_dvd_left line.H line.K) line.C)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right line.H line.K) line.A)
  have hdne:(Int.gcd line.H line.K:ℤ)≠0:=by
   exact_mod_cast line.eQ.ne'
  apply mul_right_cancel₀ hdne
  rw [Int.ediv_mul_cancel hdvd]
  calc
   (line.H/(Int.gcd line.H line.K:ℤ)*line.C-
     line.K/(Int.gcd line.H line.K:ℤ)*line.A)*
      (Int.gcd line.H line.K:ℤ)=
     (line.H/(Int.gcd line.H line.K:ℤ)*
       (Int.gcd line.H line.K:ℤ))*line.C-
      (line.K/(Int.gcd line.H line.K:ℤ)*
       (Int.gcd line.H line.K:ℤ))*line.A:=by ring
   _=line.H*line.C-line.K*line.A:=by
    rw [hHfactor,hKfactor]
theorem aN.kA
  (Q:ℕ) (W:aa) (Z0 k:ℕ)
  (hden:W.ar.eta.den=Q)
  (data:aN) (cu:data.Valid Q W Z0 k):
  data.am.bD.dm
   (W.ag.a
    (k-W.s+(ak W k).length+data.aJ.length))
   (bF W.ar (W.ag.a
    (k-W.s+(ak W k).length+data.aJ.length))):=by
 rcases cu.2.2.2.2.2.1 with ⟨fj,hactual⟩
 have hbeforePrefix:data.aJ.IsPrefix (aE W k):=by
  exact ⟨data.am.bz++fj,
   by simpa [List.append_assoc] using hactual.symm⟩
 have hraw:=gc
  Q W Z0 k hden cu.1 cu.2.1 data.je
   cu.2.2.2.1 data.aJ hbeforePrefix
 have hcanonical:=
  (data.je.ah Q data.aJ).c7
   _ _ hraw
 rw [cu.2.2.2.2.2.2] at hcanonical
 apply data.am.bD.es
  cu.2.2.2.2.1.2.2.1
 exact hcanonical
theorem jt (μ:ℚ) (G:ℕ)
  (hG:padicValNat 2 μ.den<=G):
  Odd (((2:ℚ)^G*μ).den):=by
 rw [Rat.mul_den]
 simp only [Rat.den_pow,Rat.den_ofNat,one_pow,one_mul,
  Rat.num_pow,Rat.num_ofNat]
 let a:=padicValNat 2 μ.den
 let oddPart:=μ.den.divMaxPow 2
 let d:=Nat.gcd ((2:ℤ)^G*μ.num).natAbs μ.den
 have hden:2^a*oddPart=μ.den:=by
  exact Nat.pow_padicValNat_mul_divMaxPow 2 μ.den
 have hpowDiv:2^a ∣ 2^G*μ.num.natAbs:=by
  exact (Nat.pow_dvd_pow 2 hG).trans (dvd_mul_right _ _)
 have habs:((2:ℤ)^G*μ.num).natAbs=
   2^G*μ.num.natAbs:=by
  rw [Int.natAbs_mul,Int.natAbs_pow]
  norm_num
 have hpowDen:2^a ∣ μ.den:=pow_padicValNat_dvd
 have hpowGcd:2^a ∣ d:=by
  exact Nat.dvd_gcd (by simpa [d,habs] using hpowDiv) hpowDen
 have hdDiv:d ∣ μ.den:=Nat.gcd_dvd_right _ _
 have hquotDiv:μ.den/d ∣ oddPart:=by
  have hmain:=Nat.div_dvd_div_left hdDiv hpowGcd
  have hpowPos:0< 2^a:=pow_pos (by norm_num) _
  have hoddEq:μ.den/2^a=oddPart:=by
   rw [←hden,Nat.mul_comm,Nat.mul_div_left _ hpowPos]
  simpa [hoddEq] using hmain
 have hoddPart:Odd oddPart:=by
  apply Nat.not_even_iff_odd.mp
  rw [even_iff_two_dvd]
  exact Nat.not_dvd_divMaxPow (by norm_num) μ.den_ne_zero
 simpa [d] using Odd.of_dvd_nat hoddPart hquotDiv
theorem fR (μ:ℚ) (g:ℕ)
  (hodd:Odd μ.den):
  ((2:ℚ)^g*μ-1).den=μ.den:=by
 rw [Rat.sub_ofNat_den,Rat.mul_den]
 simp only [Rat.den_pow,Rat.den_ofNat,one_pow,one_mul,
  Rat.num_pow,Rat.num_ofNat]
 have htwo:Nat.Coprime (2^g) μ.den:=
  (Nat.coprime_two_left.mpr hodd).pow_left g
 have hprod:Nat.Coprime (2^g*μ.num.natAbs) μ.den:=
  htwo.mul_left μ.reduced
 rw [Int.natAbs_mul,Int.natAbs_pow]
 norm_num
 rw [hprod.gcd_eq_one,Nat.div_one]
theorem jm (μ:ℚ) (g:ℕ) (hg:0< g)
  (hodd:Odd μ.den):
  Odd (((2:ℚ)^g*μ-1).num):=by
 let ν:=(2:ℚ)^g*μ-1
 have hden:ν.den=μ.den:=fR μ g hodd
 have hrepr:ν=
   ((2:ℚ)^g*(μ.num:ℚ)-μ.den)/μ.den:=by
  dsimp [ν]
  calc
   (2:ℚ)^g*μ-1=
     (2:ℚ)^g*((μ.num:ℚ)/μ.den)-1:=by
      rw [μ.num_div_den]
   _=((2:ℚ)^g*(μ.num:ℚ)-μ.den)/μ.den:=by
    field_simp
 have hnumRat:(ν.num:ℚ)=
   (2:ℚ)^g*(μ.num:ℚ)-μ.den:=by
  have hcanonical:=ν.num_div_den
  rw [hden] at hcanonical
  conv_rhs at hcanonical=> rw [hrepr]
  field_simp at hcanonical
  exact hcanonical
 have hnumInt:ν.num=(2:ℤ)^g*μ.num-μ.den:=by
  exact_mod_cast hnumRat
 rw [hnumInt]
 have hevenPow:Even ((2:ℤ)^g):=
  Even.pow_of_ne_zero (even_two:Even (2:ℤ)) hg.ne'
 have hevenProduct:Even ((2:ℤ)^g*μ.num):=
  hevenPow.mul_right μ.num
 exact hevenProduct.sub_odd (by exact_mod_cast hodd)
def eC:al->ℕ
 | []=> 0
 | _g::gs=> 2^al.span gs+eC gs
theorem ac.kQ (Q:ℕ) (hQ:0< Q)
  (line:ac) (aU:al):
  (line.ah Q aU).aL Q=
   (2:ℚ)^aU.span*line.aL Q-eC aU:=by
 induction aU generalizing line with
 | nil=> simp [ac.ah,al.span,eC]
 | cons g gs ih=>
   simp only [ac.ah]
   rw [ih,ac.bE Q hQ]
   simp only [al.span,List.sum_cons,eC,pow_add]
   push_cast
   ring
theorem ac.gR
  (Q:ℕ) (hQ:0< Q) (line:ac) (aU:al)
  (hspan:padicValNat 2 (line.aL Q).den<=aU.span):
  Odd ((line.ah Q aU).aL Q).den:=by
 rw [line.kQ Q hQ]
 have hden:
   ((2:ℚ)^aU.span*line.aL Q-
     eC aU).den=
    ((2:ℚ)^aU.span*line.aL Q).den:=
  Rat.sub_ofNat_den _ _
 rw [hden]
 exact jt (line.aL Q) aU.span hspan
theorem ac.lF (Q:ℕ) (hQ:0< Q)
  (line:ac) (aU:al) (hpositive:aU.cb)
  (hdenOdd:Odd (line.aL Q).den)
  (hnumOdd:Odd (line.aL Q).num):
  ((line.ah Q aU).aL Q).den=(line.aL Q).den/\
   Odd ((line.ah Q aU).aL Q).num:=by
 induction aU generalizing line with
 | nil=> exact ⟨rfl,hnumOdd⟩
 | cons g gs ih=>
   have hg:0< g:=hpositive g (by simp)
   have hgs:al.cb gs:=by
    intro x hx
    exact hpositive x (by simp [hx])
   simp only [ac.ah]
   have hden:((line.ay Q g).aL Q).den=
     (line.aL Q).den:=by
    rw [ac.bE Q hQ]
    exact fR (line.aL Q) g hdenOdd
   have hnextDenOdd:Odd ((line.ay Q g).aL Q).den:=by
    rw [hden]
    exact hdenOdd
   have hnextNumOdd:Odd ((line.ay Q g).aL Q).num:=by
    rw [ac.bE Q hQ]
    exact jm (line.aL Q) g hg hdenOdd
   obtain ⟨hfinalDen,hfinalNum⟩:=
    ih (line.ay Q g) hgs hnextDenOdd hnextNumOdd
   exact ⟨hfinalDen.trans hden,hfinalNum⟩
theorem dj (Q:ℕ) (hQ:0< Q)
  (line:ac) (ch:Int.gcd line.H line.K=1):
  line.H.natAbs=(line.aL Q).den/
   Nat.gcd (line.aL Q).den Q:=by
 have hHne:line.H≠0:=ne_of_gt line.gD
 have hHnat:0< line.H.natAbs:=Int.natAbs_pos.mpr hHne
 have hcop:Nat.Coprime line.H.natAbs line.K.natAbs:=by
  exact ch
 have hQint:(Q:ℤ)≠0:=by exact_mod_cast hQ.ne'
 have hden:(line.aL Q).den=
   Q*line.H.natAbs/Nat.gcd Q line.K.natAbs:=by
  rw [ac.aL]
  have hcast:(Q:ℚ)*(line.H:ℚ)=
    ((((Q:ℤ)*line.H:ℤ):ℚ)):=by norm_num
  rw [hcast]
  rw [←Rat.divInt_eq_div,Rat.den_divInt,
   if_neg (mul_ne_zero hQint hHne)]
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.gcd_def]
  rw [hcop.gcd_mul_right_cancel Q]
 rw [hden]
 exact show line.H.natAbs=
   (Q*line.H.natAbs/Nat.gcd Q line.K.natAbs)/
    Nat.gcd (Q*line.H.natAbs/Nat.gcd Q line.K.natAbs) Q from by
  let d:=Nat.gcd Q line.K.natAbs
  let e:=Q/d
  have hdQ:d ∣ Q:=Nat.gcd_dvd_left Q line.K.natAbs
  have hdK:d ∣ line.K.natAbs:=Nat.gcd_dvd_right Q line.K.natAbs
  have hdpos:0< d:=Nat.gcd_pos_of_pos_left line.K.natAbs hQ
  have hepos:0< e:=Nat.div_pos (Nat.le_of_dvd hQ hdQ) hdpos
  have hQeq:e*d=Q:=by
   dsimp [e]
   exact Nat.div_mul_cancel hdQ
  have hcopHd:Nat.Coprime line.H.natAbs d:=
   Nat.Coprime.of_dvd_right hdK hcop
  have hq:Q*line.H.natAbs/d=e*line.H.natAbs:=by
   rw [←hQeq]
   calc
    e*d*line.H.natAbs/d=
      (e*line.H.natAbs)*d/d:=by
     rw [Nat.mul_right_comm e d line.H.natAbs]
    _=e*line.H.natAbs:=Nat.mul_div_left _ hdpos
  rw [show Nat.gcd Q line.K.natAbs=d by rfl,hq,←hQeq,
   Nat.gcd_mul_left,hcopHd.gcd_eq_one,Nat.mul_one]
  have hcancel:e*line.H.natAbs/e=line.H.natAbs:=by
   simpa [Nat.mul_comm] using Nat.mul_div_left line.H.natAbs hepos
  exact hcancel.symm
theorem ac.gh (Q:ℕ) (line:ac)
  (aU:al):(line.ah Q aU).H=line.H:=by
 induction aU generalizing line with
 | nil=> rfl
 | cons g gs ih=>
   simp only [ac.ah]
   rw [ih]
   rfl
theorem gu (w:al) (bound cap:ℕ)
  (hcap:∀ g∈w,g<=cap):
  (w.bA bound).span<=bound+cap:=by
 induction w generalizing bound with
 | nil=> simp [al.bA,al.span]
 | cons g gs ih=>
   have hgcap:g<=cap:=hcap g (by simp)
   have htailcap:∀ x∈gs,x<=cap:=by
    intro x hx
    exact hcap x (by simp [hx])
   simp only [al.bA]
   by_cases hbg:bound<=g
   ·simp [hbg,al.span]
    omega
   ·rw [if_neg hbg]
    simp only [al.span,List.sum_cons]
    have hrec:(al.bA gs (bound-g)).sum<=
      (bound-g)+cap:=by
     simpa only [al.span] using ih (bound-g) htailcap
    omega
theorem eS {α:Type*} (u w:List α)
  (hprefix:u.IsPrefix w):u++w.drop u.length=w:=by
 nth_rw 1 [List.prefix_iff_eq_take.mp hprefix]
 exact List.take_append_drop _ _
def bY (Q:ℕ) (line:ac)
  (aU:al):al:=
 aU.bA (padicValNat 2 (line.aL Q).den)
def cY (Q:ℕ) (line:ac)
  (aU:al):al:=
 let denPrefix:=bY Q line aU
 let a6:=aU.drop denPrefix.length
 if Odd ((line.ah Q denPrefix).aL Q).num then []
 else a6.take 1
def bp (Q:ℕ) (line:ac)
  (aU:al):al:=
 bY Q line aU++cY Q line aU
def iF (Q:ℕ) (line:ac)
  (aU:al):al:=
 aU.drop (bp Q line aU).length
theorem fi (Q:ℕ) (line:ac)
  (aU:al):
  (bY Q line aU).IsPrefix aU:=by
 exact al.fL _ _
theorem gv (Q:ℕ) (line:ac)
  (aU:al):
  (cY Q line aU).IsPrefix
   (aU.drop (bY Q line aU).length):=by
 change (if Odd ((line.ah Q
   (bY Q line aU)).aL Q).num then []
  else (aU.drop (bY Q line aU).length).take 1).IsPrefix _
 by_cases hodd:Odd ((line.ah Q
   (bY Q line aU)).aL Q).num
 ·rw [if_pos hodd]
  exact List.nil_prefix
 ·rw [if_neg hodd]
  exact List.take_prefix 1 _
theorem df
  (Q:ℕ) (line:ac) (aU:al):
  bp Q line aU++
    iF Q line aU=aU:=by
 let d:=bY Q line aU
 let p:=cY Q line aU
 have hd:d++aU.drop d.length=aU:=
  eS d aU (fi Q line aU)
 have hp:p++(aU.drop d.length).drop p.length=aU.drop d.length:=
  eS p (aU.drop d.length)
   (gv Q line aU)
 change (d++p)++aU.drop (d++p).length=aU
 rw [List.length_append,←List.drop_drop]
 rw [List.append_assoc,hp,hd]
theorem ky (Q:ℕ) (line:ac)
  (aU:al):
  (bp Q line aU).IsPrefix aU:=by
 exact ⟨iF Q line aU,
  df Q line aU⟩
theorem nw (Q:ℕ) (line:ac)
  (aU:al) (hpositive:aU.cb):
  (bp Q line aU).cb:=by
 intro g hg
 exact hpositive g ((ky Q line aU).mem hg)
theorem l3 (Q:ℕ) (line:ac)
  (aU:al) (hpositive:aU.cb):
  (iF Q line aU).cb:=by
 intro g hg
 exact hpositive g (List.mem_of_mem_drop hg)
theorem kT (Q cap:ℕ) (line:ac)
  (aU:al) (hcap:∀ g∈aU,g<=cap):
  (bp Q line aU).span<=
   padicValNat 2 (line.aL Q).den+2*cap:=by
 let d:=bY Q line aU
 let p:=cY Q line aU
 have hdspan:d.span<=padicValNat 2 (line.aL Q).den+cap:=by
  exact gu aU _ cap hcap
 have hpspan:p.span<=cap:=by
  change (cY Q line aU).span<=cap
  unfold cY
  by_cases hodd:Odd ((line.ah Q
    (bY Q line aU)).aL Q).num
  ·rw [if_pos hodd]
   simp [al.span]
  ·rw [if_neg hodd]
   let a6:=aU.drop d.length
   change al.span (a6.take 1)<=cap
   have hremcap:∀ x∈a6,x<=cap:=by
    intro x hx
    exact hcap x (List.mem_of_mem_drop hx)
   cases hrem:a6 with
   | nil=> simp [al.span]
   | cons g gs=>
     simp only [List.take,al.span,List.sum_cons,List.sum_nil,
      add_zero]
     apply hremcap g
     rw [hrem]
     exact List.mem_cons_self
 change al.span (d++p)<=_
 simp only [al.span,List.sum_append] at hdspan hpspan ⊢
 omega
theorem ig (Q:ℕ) (hQ:0< Q)
  (line:ac):line.bW.aL Q=line.aL Q:=by
 calc
  line.bW.aL Q=
    line.bW.aq.aL Q:=
   (ac.cA Q hQ line.bW).symm
  _=line.aq.aL Q:=by
   rw [line.e3]
  _=line.aL Q:=ac.cA Q hQ line
theorem iT (μ:ℚ) (hμ:μ∈Set.Ioo (0:ℚ) 1):
  1< μ.den:=by
 have hnumPos:0< μ.num:=Rat.num_pos.mpr hμ.1
 have hnumPos':(1:ℤ)<=μ.num:=(Int.add_one_le_iff).2 hnumPos
 have hnumLtDenQ:(μ.num:ℚ)< μ.den:=by
  have hdenPos:(0:ℚ)< μ.den:=by positivity
  apply (div_lt_one hdenPos).mp
  rw [μ.num_div_den]
  exact hμ.2
 have hnumLtDen:μ.num< (μ.den:ℤ):=by exact_mod_cast hnumLtDenQ
 omega
theorem eN (μ:ℚ):
  ao μ=.interior↔μ∈Set.Ioo (0:ℚ) 1:=by
 by_cases hzero:μ=0
 ·simp [ao,hzero]
 by_cases hone:μ=1
 ·simp [ao,hone]
 by_cases hi:0< μ/\μ< 1
 ·simp [ao,hzero,hone,hi]
 ·simp [ao,hzero,hone,hi]
theorem l4 (Q:ℕ) (hQ:0< Q)
  (line:ac) (aU:al) (hpositive:aU.cb)
  (hcross:padicValNat 2 (line.aL Q).den<=aU.span)
  (hproper:(bp Q line aU).span< aU.span):
  let cE:=line.ah Q (bp Q line aU)
  Odd (cE.aL Q).den/\Odd (cE.aL Q).num:=by
 let d:=bY Q line aU
 let a6:=aU.drop d.length
 let afterDen:=line.ah Q d
 have hdspan:padicValNat 2 (line.aL Q).den<=d.span:=by
  exact al.fP aU _ hcross
 have hdOdd:Odd (afterDen.aL Q).den:=by
  exact line.gR Q hQ d hdspan
 by_cases hnum:Odd (afterDen.aL Q).num
 ·have hbefore:bp Q line aU=d:=by
   simp [bp,cY,d,afterDen,hnum]
  simpa [hbefore,afterDen] using And.intro hdOdd hnum
 ·have hremNonempty:a6≠[]:=by
   intro hrem
   have hdEq:d=aU:=by
    have happ:=eS d aU
     (fi Q line aU)
    simpa [a6,hrem] using happ
   have hbefore:bp Q line aU=d:=by
    simp [bp,cY,d,a6,
     afterDen,hnum,hrem]
   rw [hbefore,hdEq] at hproper
   exact (Nat.lt_irrefl _ hproper)
  obtain ⟨g,gs,hrem⟩:=List.exists_cons_of_ne_nil hremNonempty
  have hgmem:g∈aU:=by
   have hgdrop:g∈aU.drop d.length:=by
    change g∈a6
    rw [hrem]
    exact List.mem_cons_self
   exact List.mem_of_mem_drop hgdrop
  have hg:0< g:=hpositive g hgmem
  have hbefore:bp Q line aU=d++[g]:=by
   simp [bp,cY,d,a6,
    afterDen,hnum,hrem]
  have hslope:
    (line.ah Q (bp Q line aU)).aL Q=
     (afterDen.ay Q g).aL Q:=by
   rw [hbefore,ac.cO]
   rfl
  dsimp only
  rw [hslope,ac.bE Q hQ]
  exact ⟨by
    rw [fR (afterDen.aL Q) g hdOdd]
    exact hdOdd,
   jm (afterDen.aL Q) g hg hdOdd⟩
def ib (Q:ℕ) (line:ac)
  (aU:al):av:=
 let aJ:=bp Q line aU
 let raw:=line.ah Q aJ
 let start:=raw.bW
 let bz:=iF Q line aU
 {bD:=start
  bz:=bz
  mY:=av.e5 Q start bz
  q:=(raw.aL Q).den}
theorem l2 (Q:ℕ) (hQ:0< Q)
  (line:ac) (aU:al) (hpositive:aU.cb)
  (cp:aO Q line aU)
  (hcross:padicValNat 2 (line.aL Q).den<=aU.span)
  (hproper:(bp Q line aU).span< aU.span):
  (ib Q line aU).Valid Q:=by
 let aJ:=bp Q line aU
 let raw:=line.ah Q aJ
 let start:=raw.bW
 let bz:=iF Q line aU
 have hdecomp:aJ++bz=aU:=
  df Q line aU
 have hsplit:
   aO Q line aJ/\
    aO Q raw bz:=by
  apply (eb Q line aJ bz).mp
  rw [hdecomp]
  exact cp
 have hrawInterior:ao (raw.aL Q)=.interior:=by
  have hzero:=(a7 Q raw bz).mp
   hsplit.2 0 (by simp)
  simpa [ac.ah] using hzero
 have hstartSlope:start.aL Q=raw.aL Q:=by
  exact ig Q hQ raw
 have hstartInterior:ao (start.aL Q)=.interior:=by
  rw [hstartSlope]
  exact hrawInterior
 have hstartTrajectory:aO Q start bz:=by
  rw [a7]
  intro r hr
  have hrawState:=
   (a7 Q raw bz).mp hsplit.2 r hr
  rw [start.cC Q hQ raw (bz.take r)
   hstartSlope]
  exact hrawState
 have hoddRaw:=l4 Q hQ line aU hpositive
  hcross hproper
 change Odd ((line.ah Q aJ).aL Q).den/\
   Odd ((line.ah Q aJ).aL Q).num at hoddRaw
 have hoddStartDen:Odd (start.aL Q).den:=by
  rw [hstartSlope]
  exact hoddRaw.1
 have hoddStartNum:Odd (start.aL Q).num:=by
  rw [hstartSlope]
  exact hoddRaw.2
 have hgapsPositive:bz.cb:=
  l3 Q line aU hpositive
 have hallOdd:∀ r ≤ bz.length,
   ((start.ah Q (bz.take r)).aL Q).den=
     (start.aL Q).den/\
    Odd ((start.ah Q (bz.take r)).aL Q).num:=by
  intro r hr
  apply start.lF Q hQ (bz.take r)
  ·intro g hg
   exact hgapsPositive g (List.mem_of_mem_take hg)
  ·exact hoddStartDen
  ·exact hoddStartNum
 have hqEq:(raw.aL Q).den=(start.aL Q).den:=by
  rw [hstartSlope]
 have hstartIoo:start.aL Q∈Set.Ioo (0:ℚ) 1:=
  (eN _).mp hstartInterior
 have hqOne:1< (raw.aL Q).den:=by
  rw [hqEq]
  exact iT (start.aL Q) hstartIoo
 refine ⟨hQ,hgapsPositive,raw.g0,
  rfl,hqOne,?_,?_⟩
 ·exact hoddRaw.1
 ·intro μ hμ
  change μ∈av.e5 Q start bz at hμ
  unfold av.e5 at hμ
  rcases List.mem_map.mp hμ with ⟨r,hr,rfl⟩
  have hrle:r<=bz.length:=by
   rw [List.mem_range] at hr
   omega
  have hinteriorState:=
   (a7 Q start bz).mp
    hstartTrajectory r hrle
  have hoddState:=hallOdd r hrle
  exact ⟨(eN _).mp hinteriorState,
   hoddState.1.trans hqEq.symm,hoddState.2⟩
def bl (Q:ℕ) (W:aa) (k:ℕ)
  (line:ac):al:=
 c6 Q line (aE W k)
def ej (Q:ℕ) (W:aa) (k:ℕ)
  (line:ac):aN:=
 let aU:=bl Q W k line
 {je:=line
  aJ:=bp Q line aU
  am:=ib Q line aU}
theorem lV (Q:ℕ) (hQ:0< Q)
  (W:aa) (Z0 k:ℕ) (line:ac)
  (hsk:W.s<=k) (hk:k∈bv W Z0)
  (hfrequent:cf W Z0 (ak W k))
  (hoccurrence:cD W Z0 (ak W k) line)
  (hlineInterior:ao (line.aL Q)=.interior)
  (hcross:padicValNat 2 (line.aL Q).den<=
   (bl Q W k line).span)
  (hproper:(bp Q line
    (bl Q W k line)).span<
   (bl Q W k line).span):
  (ej Q W k line).Valid Q W Z0 k:=by
 let aU:=bl Q W k line
 let aJ:=bp Q line aU
 let am:=ib Q line aU
 have hactualPositive:(aE W k).cb:=by
  intro g hg
  exact iG W k g (List.mem_of_mem_drop hg)
 have hwordPrefix:aU.IsPrefix (aE W k):=
  gz Q line _
 have hwordPositive:aU.cb:=by
  intro g hg
  exact hactualPositive g (hwordPrefix.mem hg)
 have hwordInterior:aO Q line aU:=
  j4 Q line _ hlineInterior
 have hsegmentValid:am.Valid Q:=by
  exact l2 Q hQ line aU hwordPositive
   hwordInterior (by simpa [aU] using hcross)
   (by simpa [aU,aJ] using hproper)
 rcases hwordPrefix with ⟨fj,hafter⟩
 have hstabilized:aJ++am.bz=aU:=by
  exact df Q line aU
 refine ⟨hsk,hk,hfrequent,hoccurrence,hsegmentValid,?_,?_⟩
 ·refine ⟨fj,?_⟩
  calc
   aE W k=aU++fj:=hafter.symm
   _=(aJ++am.bz)++fj:=by rw [hstabilized]
   _=aJ++am.bz++fj:=rfl
 ·change (line.ah Q aJ).aq=
   (line.ah Q aJ).bW.aq
  exact (line.ah Q aJ).e3.symm
theorem jq (C L:ℕ) (hC:0< C):
  Nat.log 2 (C*2^L)=Nat.log 2 C+L:=by
 induction L with
 | zero=> simp
 | succ L ih=>
   rw [pow_succ]
   rw [←Nat.mul_assoc,Nat.log_mul_base Nat.one_lt_two]
   ·rw [ih]
    omega
   ·exact mul_ne_zero hC.ne' (pow_ne_zero _ (by norm_num))
theorem iy (line:ac):
  (line.bW.H:ℝ)<=line.H:=by
 have hfactor:line.a3*
   (line.bu:ℤ)=line.H:=
  Int.ediv_mul_cancel (Int.gcd_dvd_left line.H line.K)
 have hfactorReal:(line.a3:ℝ)*
   (line.bu:ℝ)=line.H:=by
  exact_mod_cast hfactor
 have hdOne:(1:ℝ)<=line.bu:=by
  exact_mod_cast line.eQ
 have hpNonneg:(0:ℝ)<=line.a3:=by
  exact_mod_cast line.ee.le
 change (line.a3:ℝ)<=line.H
 nlinarith
theorem ft
  (Q:ℕ) (hQ:0< Q) (W:aa) (Z0:ℕ)
  (e:az) (base:ac)
  (hden:W.ar.eta.den=Q)
  (hcutoff:1< aD W)
  (hbase:cD W Z0 (ak W e.1) base)
  (hlong:bC W Z0 e):
  ao (base.aL Q)=.interior/\
   W.a2 e/8<=(bl Q W e.1 base).span:=by
 rcases hlong.2.2 with ⟨line,bz,hcontinuation,cp,hspan⟩
 have hcanonical:=fb W Z0
  (ak W e.1) hcutoff hlong.2.1 base line
  hbase hcontinuation.1
 have hslope:base.aL Q=line.aL Q:=by
  calc
   base.aL Q=base.aq.aL Q:=
    (base.cA Q hQ).symm
   _=line.aq.aL Q:=by rw [hcanonical]
   _=line.aL Q:=line.cA Q hQ
 have hinteriorQ:aO Q line bz:=by
  simpa only [hden] using cp
 have hlineInterior:ao (line.aL Q)=.interior:=by
  have hzero:=(a7 Q line bz).mp
   hinteriorQ 0 (by simp)
  simpa [ac.ah] using hzero
 have hbaseInterior:ao (base.aL Q)=.interior:=by
  rw [hslope]
  exact hlineInterior
 have hbaseTrajectory:aO Q base bz:=by
  rw [a7]
  intro r hr
  have hstate:=(a7 Q line bz).mp
   hinteriorQ r hr
  rw [base.cC Q hQ line
   (bz.take r) hslope]
  exact hstate
 have hprefix:bz.IsPrefix (aE W e.1):=
  hcontinuation.2.1
 have hmaxPrefix:bz.IsPrefix
   (bl Q W e.1 base):=by
  exact ki Q base _ bz hprefix hbaseTrajectory
 have hspanNat:bz.span<=
   (bl Q W e.1 base).span:=by
  rcases hmaxPrefix with ⟨tail,c9⟩
  rw [←c9]
  simp [al.span]
 refine ⟨hbaseInterior,hspan.trans ?_⟩
 exact_mod_cast hspanNat
theorem fD
  (Q:ℕ) (hQ:0< Q) (gap:dF Q)
  (Clock:ℝ) (hClock:0< Clock)
  (W:aa) (L k:ℕ) (base:ac)
  (hlevel:W.L=L)
  (ch:Int.gcd base.H base.K=1)
  (hheight:(base.H:ℝ)<=
   Clock*W.X/aD W)
  (hfrequencyOne:(1:ℝ)<=aD W)
  (hL:Nat.log 2 (Q*Nat.ceil Clock)+
   2*(gap.bR+1)<=L)
  (hcap:∀ g∈aE W k,
   g<=L+gap.bR+1):
  padicValNat 2 (base.aL Q).den<=4*L/\
   (bp Q base
    (bl Q W k base)).span<=4*L:=by
 have hfrequencyPos:(0:ℝ)< aD W:=
  lt_of_lt_of_le zero_lt_one hfrequencyOne
 have hstepBase:(base.H:ℝ)<=Clock*W.X:=by
  refine hheight.trans ?_
  rw [div_le_iff₀ hfrequencyPos]
  have hnonneg:(0:ℝ)<=Clock*W.X:=by positivity
  nlinarith
 have hHnatReal:(base.H.natAbs:ℝ)=(base.H:ℝ):=by
  have hHnatInt:(base.H.natAbs:ℤ)=base.H:=
   Int.natAbs_of_nonneg base.gD.le
  calc
   (base.H.natAbs:ℝ)=((base.H.natAbs:ℤ):ℝ):=by norm_num
   _=(base.H:ℝ):=by rw [hHnatInt]
 have hClockCeil:Clock<=(Nat.ceil Clock:ℝ):=Nat.le_ceil Clock
 have hHceilReal:(base.H.natAbs:ℝ)<=
   (Nat.ceil Clock:ℝ)*W.X:=by
  rw [hHnatReal]
  have hXnonneg:(0:ℝ)<=W.X:=by positivity
  exact hstepBase.trans (mul_le_mul_of_nonneg_right hClockCeil hXnonneg)
 have hHceil:base.H.natAbs<=Nat.ceil Clock*W.X:=by
  exact_mod_cast hHceilReal
 let q:=(base.aL Q).den
 let d:=Nat.gcd q Q
 have hdvd:d ∣ q:=Nat.gcd_dvd_left q Q
 have hdQ:d<=Q:=Nat.gcd_le_right q hQ
 have hqboundH:q<=base.H.natAbs*Q:=by
  have hformula:=dj Q hQ base ch
  calc
   q=q/d*d:=(Nat.div_mul_cancel hdvd).symm
   _<=q/d*Q:=Nat.mul_le_mul_left _ hdQ
   _=base.H.natAbs*Q:=by rw [hformula]
 have hqbound:q<=(Q*Nat.ceil Clock)*2^L:=by
  have hX:W.X=2^L:=by
   rw [aa.X,a4,hlevel]
  rw [hX] at hHceil
  calc
   q<=base.H.natAbs*Q:=hqboundH
   _<=(Nat.ceil Clock*2^L)*Q:=
    Nat.mul_le_mul_right Q hHceil
   _=(Q*Nat.ceil Clock)*2^L:=by ring
 have hCpos:0< Q*Nat.ceil Clock:=by
  exact mul_pos hQ (Nat.ceil_pos.mpr hClock)
 have hpadic:padicValNat 2 q<=Nat.log 2 (Q*Nat.ceil Clock)+L:=by
  calc
   padicValNat 2 q<=Nat.log 2 q:=padicValNat_le_nat_log q
   _<=Nat.log 2 ((Q*Nat.ceil Clock)*2^L):=
    Nat.log_mono_right hqbound
   _=Nat.log 2 (Q*Nat.ceil Clock)+L:=
    jq _ _ hCpos
 have hwordPrefix:(bl Q W k base).IsPrefix
   (aE W k):=
  gz Q base _
 have hwordCap:∀ g∈bl Q W k base,
   g<=L+gap.bR+1:=by
  intro g hg
  exact hcap g (hwordPrefix.mem hg)
 have hstabilization:=kT Q
  (L+gap.bR+1) base (bl Q W k base)
  hwordCap
 have hpadic':padicValNat 2 (base.aL Q).den<=
   Nat.log 2 (Q*Nat.ceil Clock)+L:=by
  simpa only [q] using hpadic
 constructor<;> omega
theorem gI
  (cd:ℝ) (hkappa:0< cd)
  (W:aa) (L Z0:ℕ) (e:az)
  (hoffset:W.s=Nat.floor (cd*(L:ℝ)))
  (hZ:(64:ℝ)<=cd*(Z0:ℝ))
  (hlarge:e∈W.dO Z0):
  (4*L:ℝ)< W.a2 e/16:=by
 have hmLower:cd*(L:ℝ)< (W.m:ℝ):=by
  rw [aa.m,hoffset]
  simpa only [Nat.cast_add,Nat.cast_one] using
   (Nat.lt_floor_add_one (cd*(L:ℝ)))
 have hZpos:(0:ℝ)< Z0:=by
  have hkZpos:(0:ℝ)< cd*(Z0:ℝ):=
   lt_of_lt_of_le (by norm_num) hZ
  nlinarith
 have hmul:cd*(L:ℝ)*(Z0:ℝ)<
   (W.m:ℝ)*Z0:=
  mul_lt_mul_of_pos_right hmLower hZpos
 have hsixtyfour:(64:ℝ)*L<=
   cd*Z0*L:=by
  have:=mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg L)
  nlinarith
 have hexcess:(W.m:ℝ)*Z0< W.a2 e:=by
  simpa only [Set.mem_ofPred_eq] using hlarge.2
 nlinarith
def eK (Q:ℕ) (W:aa) (Z0:ℕ)
  (b4:ℝ) (k:ℕ) (data:aN):Prop:=
 data.Valid Q W Z0 k/\
  ∀ e:az,e.1=k->bC W Z0 e->
   W.a2 e/16<=data.am.span/\
   1<=data.am.cS/\
   data.am.cS<=W.m/\
   (data.am.bD.H:ℝ)<=
    b4*W.X/aD W
theorem i1
  (Q:ℕ) (hQ:0< Q) (W:aa) (L Z0 k:ℕ)
  (Clock:ℝ) (base:ac)
  (hden:W.ar.eta.den=Q)
  (hcutoff:1< aD W)
  (hsk:W.s<=k) (hk:k∈bv W Z0)
  (hfrequent:cf W Z0 (ak W k))
  (hoccurrence:cD W Z0 (ak W k) base)
  (_hprimitive:Int.gcd base.H base.K=1)
  (hheight:(base.H:ℝ)<=Clock*W.X/aD W)
  (hpadicFour:padicValNat 2 (base.aL Q).den<=4*L)
  (hbeforeFour:(bp Q base
   (bl Q W k base)).span<=4*L)
  (hfourAll:∀ e:az,e.1=k->
   bC W Z0 e->(4*L:ℝ)< W.a2 e/16)
  (seed:az) (hseedFirst:seed.1=k)
  (hseed:bC W Z0 seed):
  eK Q W Z0 Clock k
   (ej Q W k base):=by
 have hseedAnchor:=ft Q hQ W Z0 seed base
  hden hcutoff (by simpa only [hseedFirst] using hoccurrence) hseed
 have hseedFour:=hfourAll seed hseedFirst hseed
 have hcross:padicValNat 2 (base.aL Q).den<=
   (bl Q W k base).span:=by
  have hwordLower:W.a2 seed/8<=
    (bl Q W k base).span:=by
   simpa only [hseedFirst] using hseedAnchor.2
  have hpadicReal:(padicValNat 2 (base.aL Q).den:ℝ)<=
    4*L:=by exact_mod_cast hpadicFour
  have hcrossReal:(padicValNat 2 (base.aL Q).den:ℝ)<
    (bl Q W k base).span:=by
   nlinarith
  exact_mod_cast hcrossReal.le
 have hproper:(bp Q base
   (bl Q W k base)).span<
   (bl Q W k base).span:=by
  have hwordLower:W.a2 seed/8<=
    (bl Q W k base).span:=by
   simpa only [hseedFirst] using hseedAnchor.2
  have hbeforeReal:((bp Q base
    (bl Q W k base)).span:ℝ)<=4*L:=by
   exact_mod_cast hbeforeFour
  have hproperReal:((bp Q base
    (bl Q W k base)).span:ℝ)<
    (bl Q W k base).span:=by
   nlinarith
  exact_mod_cast hproperReal
 have hbaseInterior:ao (base.aL Q)=.interior:=by
  simpa only [hseedFirst] using hseedAnchor.1
 have cu:(ej Q W k base).Valid Q W Z0 k:=
  lV Q hQ W Z0 k base hsk hk hfrequent
   hoccurrence hbaseInterior hcross hproper
 refine ⟨cu,?_⟩
 intro e heFirst hlong
 have hanchor:=ft Q hQ W Z0 e base
  hden hcutoff (by simpa only [heFirst] using hoccurrence) hlong
 have hwordLower:W.a2 e/8<=
   (bl Q W k base).span:=by
  simpa only [heFirst] using hanchor.2
 have hfour:=hfourAll e heFirst hlong
 let data:=ej Q W k base
 let aJ:=bp Q base
  (bl Q W k base)
 let am:=ib Q base
  (bl Q W k base)
 have hdecomp:aJ++am.bz=
   bl Q W k base:=by
  exact df Q base
   (bl Q W k base)
 have hspanEq:(bl Q W k base).span=
   aJ.span+am.span:=by
  rw [←hdecomp]
  simp [av.span,al.span]
 have hspanEqReal:((bl Q W k base).span:ℝ)=
   aJ.span+am.span:=by exact_mod_cast hspanEq
 have hbeforeReal:(aJ.span:ℝ)<=4*L:=by
  exact_mod_cast hbeforeFour
 have hsegmentLower:W.a2 e/16<=(am.span:ℝ):=by
  nlinarith
 have hexcessPos:0< W.a2 e:=by
  have hlarge:=hlong.1.2
  have hnonneg:(0:ℝ)<=W.m*Z0:=by positivity
  linarith
 have hsegmentSpanPos:0< am.span:=by
  have hreal:(0:ℝ)< am.span:=by nlinarith
  exact_mod_cast hreal
 have hsegmentCountPos:1<=am.cS:=by
  have hne:am.bz≠[]:=by
   intro hempty
   simp [av.span,al.span,hempty] at hsegmentSpanPos
  change 1<=am.bz.length
  have hlengthPos:0< am.bz.length:=
   List.length_pos_iff.mpr hne
  omega
 have hsegmentCountLe:am.cS<=W.m:=by
  rcases cu.2.2.2.2.2.1 with ⟨fj,hactual⟩
  have hactual':aE W k=
    aJ++am.bz++fj:=by
   simpa only [data,aJ,am,ej] using hactual
  have hlength:am.bz.length<=
    (aE W k).length:=by
   rw [hactual']
   simp only [List.length_append]
   omega
  exact hlength.trans (dz W k)
 have hstartHeight:(am.bD.H:ℝ)<=
   Clock*W.X/aD W:=by
  have hreduce:=iy
   (base.ah Q aJ)
  have hraw:((base.ah Q aJ).H:ℝ)=
    (base.H:ℝ):=by
   rw [ac.gh]
  change (((base.ah Q aJ).bW.H:ℤ):ℝ)<=
   Clock*W.X/aD W
  rw [hraw] at hreduce
  exact hreduce.trans hheight
 change W.a2 e/16<=
   (ej Q W k base).am.span/\_
 simpa only [ej,data,aJ,am] using
  And.intro hsegmentLower
   (And.intro hsegmentCountPos (And.intro hsegmentCountLe hstartHeight))
theorem m7 (ad:br)
  (gap:dF ad.Q):
  ∃ b4:ℝ,0< b4/\∃ Zmin:ℕ,
   ∀ Z0:ℕ,Zmin<=Z0->
    ∀ F:db,F.cW ad->
     ∀ᶠ L:ℕ in atTop,
      ∃ aw:aW,
       cB ad.Q (F.aG L) Z0 aw/\
       ∀ e:az,bC (F.aG L) Z0 e->
        ∃ data:aN,
         aw e.1=some data/\
         data.Valid ad.Q (F.aG L) Z0 e.1/\
         (F.aG L).a2 e/16<=data.am.span/\
         1<=data.am.cS/\
         data.am.cS<=(F.aG L).m/\
         (data.am.bD.H:ℝ)<=
          b4*(F.aG L).X/
           aD (F.aG L):=by
 classical
 obtain ⟨Cline,Clock,hClock,hlocking⟩:=
  lh ad.Q ad.kH
 obtain ⟨CQ,hCQ,hfirstExists⟩:=gd ad
 let Cdiscard:ℕ:=Nat.log 2 (ad.Q*Nat.ceil Clock)+
  2*(gap.bR+1)
 let Zfirst:ℕ:=Nat.ceil
  (2*ad.af.iv/ad.aC.cd)
 let Zdense:ℕ:=Nat.ceil (64/ad.aC.cd)
 let Zmin:ℕ:=max Zfirst Zdense
 refine ⟨Clock,hClock,Zmin,?_⟩
 intro Z0 hZ0 F hF
 have hZfirst:Zfirst<=Z0:=(le_max_left _ _).trans hZ0
 have hZdense:Zdense<=Z0:=(le_max_right _ _).trans hZ0
 have hZreal:(64:ℝ)<=
   ad.aC.cd*(Z0:ℝ):=by
  have hquot:64/ad.aC.cd<=(Z0:ℝ):=
   (Nat.le_ceil _).trans (by exact_mod_cast hZdense)
  simpa [mul_comm] using
   (div_le_iff₀ ad.aC.fr).mp hquot
 have hfirstEvent:=hfirstExists Z0
  (by simpa only [Zfirst] using hZfirst) F hF
 have hgapEvent:=cR ad gap F hF
 let lineSlack:ℝ:=ad.af.iv-2
 have hlineSlack:0< lineSlack:=by
  dsimp [lineSlack]
  linarith [ad.af.lf]
 have hnatTop:Tendsto (fun L:ℕ=> (L:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop
 have hlineTop:Tendsto (fun L:ℕ=> lineSlack*(L:ℝ))
   atTop atTop:=Filter.Tendsto.const_mul_atTop hlineSlack hnatTop
 have hlineEvent:∀ᶠ L:ℕ in atTop,
   (Cline:ℝ)< lineSlack*(L:ℝ):=
  hlineTop.eventually_gt_atTop Cline
 filter_upwards [hfirstEvent,hgapEvent,hlineEvent,
  eventually_ge_atTop (max Cdiscard 1)]
   with L hfirstL hgapL hlineL hL
 let W:=F.aG L
 have hden:W.ar.eta.den=ad.Q:=by
  change (F.aG L).ar.eta.den=ad.Q
  rw [F.g6,hF.1]
 have hstruct:W.af=ad.af:=by
  change (F.aG L).af=ad.af
  rw [F.d9,hF.2.1]
 have hentropy:W.aC=ad.aC:=by
  change (F.aG L).aC=ad.aC
  rw [F.gO,hF.2.2.1]
 have hlevel:W.L=L:=F.du L
 have hLdiscard:Cdiscard<=L:=(le_max_left _ _).trans hL
 have hLone:1<=L:=(le_max_right _ _).trans hL
 have hfrequency:1< aD W:=by
  unfold aD
  have hX:(1:ℝ)< W.X:=by
   rw [aa.X,hlevel,a4]
   exact_mod_cast (one_lt_pow₀ (by norm_num:1< (2:ℕ))
    (Nat.ne_of_gt hLone))
  apply Real.one_lt_rpow hX
  rw [hstruct]
  linarith [ad.af.mi]
 have hfrequencyOne:(1:ℝ)<=aD W:=hfrequency.le
 have hoffset:W.s=
   Nat.floor (ad.aC.cd*(L:ℝ)):=by
  change (F.aG L).s=_
  rw [F.jY,hF.2.2.1]
 have candidateExists (k:ℕ)
   (hexists:∃ seed:az,
    seed.1=k/\bC W Z0 seed):
   ∃ data:aN,
    eK ad.Q W Z0 Clock k data:=by
  obtain ⟨seed,hseedFirst,hseed⟩:=hexists
  have hk:k∈bv W Z0:=by
   rw [bv,Finset.mem_filter]
   refine ⟨?_,seed.2,?_,?_⟩
   ·simpa only [hseedFirst] using hseed.1.1.1
   ·simpa only [hseedFirst] using hseed.1.1.2
   ·simpa only [←hseedFirst,Prod.eta,Set.mem_ofPred_eq] using
     hseed.1.2
  let p:=ak W k
  have hpMem:p∈bf W Z0:=by
   rw [bf,Finset.mem_image]
   exact ⟨k,hk,rfl⟩
  have hpData:=hfirstL seed hseed.1
  dsimp only at hpData
  have hpLower:ad.af.iv*(L:ℝ)< (p.span:ℝ):=by
   have hpLower':=hpData.1
   change W.af.iv*(W.L:ℝ)<
    (ak W seed.1).span at hpLower'
   rw [hstruct,hlevel,hseedFirst] at hpLower'
   exact hpLower'
  have hsk:W.s<=k:=by
   by_contra hnot
   have hpzero:p=[]:=by
    dsimp [p,ak]
    simp [aa.aI,al.bQ,hnot]
   have hCaffPos:0< ad.af.iv:=
    lt_trans (by norm_num) ad.af.lf
   rw [hpzero] at hpLower
   simp [al.span] at hpLower
   have hLpos:(0:ℝ)< L:=by exact_mod_cast hLone
   nlinarith
  have hpLong:2*W.L+Cline< p.span:=by
   have htarget:((2*W.L+Cline:ℕ):ℝ)<
     (p.span:ℝ):=by
    rw [hlevel]
    push_cast
    dsimp [lineSlack] at hlineL
    nlinarith
   exact_mod_cast htarget
  have hfrequent:cf W Z0 p:=by
   simpa only [p,hseedFirst] using hseed.2.1
  rcases hlocking W hden Z0 p hpMem hpLong hfrequent with
   ⟨base,hoccurrence,ch,hheight⟩
  have hcap:∀ g∈aE W k,
    g<=L+gap.bR+1:=by
   intro g hg
   apply hgapL k
   ·simpa only [hseedFirst] using hseed.1.1.1
   ·exact List.mem_of_mem_drop hg
  have hdiscard:=fD
   ad.Q ad.kH gap Clock hClock W L k base hlevel
   ch hheight hfrequencyOne
   (by simpa only [Cdiscard] using hLdiscard) hcap
  have hfourAll:∀ e:az,e.1=k->
    bC W Z0 e->
    (4*L:ℝ)< W.a2 e/16:=by
   intro e _heFirst heLong
   exact gI ad.aC.cd
    ad.aC.fr W L Z0 e hoffset hZreal heLong.1
  refine ⟨ej ad.Q W k base,?_⟩
  exact i1 ad.Q ad.kH W L Z0 k Clock
   base hden hfrequency hsk hk hfrequent hoccurrence ch hheight
   hdiscard.1 hdiscard.2 hfourAll seed hseedFirst hseed
 let aw:aW:=fun k=>
  if h:∃ data:aN,
    eK ad.Q W Z0 Clock k data then
   some (Classical.choose h)
  else none
 refine ⟨aw,?_,?_⟩
 ·intro k data cn
  dsimp only [aw] at cn
  split at cn
  next hgood=>
   simp only [Option.some.injEq] at cn
   subst data
   exact (Classical.choose_spec hgood).1
  next hnone=> simp at cn
 ·intro e hlong
  have hexists:∃ data:aN,
    eK ad.Q W Z0 Clock e.1 data:=
   candidateExists e.1 ⟨e,rfl,hlong⟩
  let data:aN:=Classical.choose hexists
  have hgood:eK ad.Q W Z0 Clock e.1 data:=
   Classical.choose_spec hexists
  have hfacts:=hgood.2 e rfl hlong
  refine ⟨data,?_,hgood.1,hfacts⟩
  dsimp only [aw]
  rw [dif_pos hexists]
theorem gG (Q X:ℕ) (hQ:0< Q)
  (line:ac) (ch:Int.gcd line.H line.K=1):
  line.H.natAbs=(line.aL Q).den/Nat.gcd (line.aL Q).den Q/\
   (eg X line).Finite/\
   ((eg X line).ncard:ℝ)<=
    1+4*Q*X/(line.aL Q).den:=by
 have hden:=dj Q hQ line ch
 refine ⟨hden,?_⟩
 let C:ℤ:=3*(X:ℤ)-line.A
 let J:ℤ:=-line.H
 let B:ℤ:=4*(X:ℤ)
 have hJ:J< 0:=by
  dsimp [J]
  exact neg_lt_zero.mpr line.gD
 have hB:0<=B:=by
  dsimp [B]
  positivity
 have hbound:∀ t∈eg X line,
   0<=C+J*t/\C+J*t<=B:=by
  intro t ht
  change-(X:ℤ)<=line.A+line.H*t/\
   line.A+line.H*t<=3*X at ht
  dsimp [C,J,B]
  constructor<;> linarith
 have hcount:=ir
  (eg X line) C J B hJ hB hbound
 refine ⟨hcount.1,hcount.2.trans ?_⟩
 have hHreal:(0:ℝ)< line.H:=by exact_mod_cast line.gD
 have hqreal:(0:ℝ)< (line.aL Q).den:=by positivity
 have hHnatcast:(line.H.natAbs:ℝ)=(line.H:ℝ):=by
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos hHreal]
 have hqle_nat:(line.aL Q).den<=Q*line.H.natAbs:=by
  let q:=(line.aL Q).den
  let g:=Nat.gcd q Q
  have hgdiv:g ∣ q:=Nat.gcd_dvd_left q Q
  have hqeq:q/g*g=q:=Nat.div_mul_cancel hgdiv
  have hHg:line.H.natAbs*g=q:=by
   rw [hden]
   exact hqeq
  have hgQ:g<=Q:=Nat.gcd_le_right q hQ
  calc
   (line.aL Q).den=line.H.natAbs*g:=by
    simpa [q] using hHg.symm
   _<=line.H.natAbs*Q:=Nat.mul_le_mul_left _ hgQ
   _=Q*line.H.natAbs:=Nat.mul_comm _ _
 have hqle:((line.aL Q).den:ℝ)<=
   (Q:ℝ)*(line.H:ℝ):=by
  rw [←hHnatcast]
  exact_mod_cast hqle_nat
 have hcross:(4:ℝ)*X*(line.aL Q).den<=
   (4*Q*X)*line.H:=by
  have:=mul_le_mul_of_nonneg_left hqle
   (show (0:ℝ)<=4*X by positivity)
  nlinarith
 have hdiv:(4:ℝ)*X/line.H<=
   4*Q*X/(line.aL Q).den:=by
  exact (div_le_div_iff₀ hHreal hqreal).2 hcross
 simpa [C,J,B] using add_le_add_left hdiv 1
theorem mG (Q:ℕ) (hQ:0< Q):
  ∃ cspan:ℝ,0< cspan/\
   ∀ am:av,
    am.Valid Q->0< am.cS->
    cspan*Real.rpow 2 ((am.span:ℝ)/am.cS)<=am.q:=by
 refine ⟨(1:ℝ)/2,by norm_num,?_⟩
 intro am cm hcount
 rcases cm with
  ⟨_hQ,_hpositive,_hprimitive,htrace,_hq_one,_hq_odd,hslopes⟩
 have hlength:0< am.bz.length:=by
  simpa [av.cS] using hcount
 let g:=am.bz.maximum_of_length_pos hlength
 have hgmem:g∈am.bz:=
  am.bz.maximum_of_length_pos_mem hlength
 have hallg:∀ x∈am.bz,x<=g:=by
  intro x hx
  exact am.bz.le_maximum_of_length_pos_of_mem hx hlength
 have hsum:am.bz.sum<=am.bz.length*g:=by
  simpa using am.bz.sum_le_card_nsmul g hallg
 have hsumReal:(am.bz.sum:ℝ)<=
   (am.bz.length:ℝ)*g:=by
  exact_mod_cast hsum
 have havg:(am.span:ℝ)/am.cS<=(g:ℝ):=by
  rw [av.span,av.cS,
   al.span]
  exact (div_le_iff₀
   (by positivity:(0:ℝ)< am.bz.length)).2 (by
    simpa [mul_comm] using hsumReal)
 obtain ⟨r,hr,hget⟩:=List.getElem_of_mem hgmem
 have hμmemTrace:
   (am.bD.ah Q (am.bz.take r)).aL Q∈
    av.e5 Q am.bD am.bz:=by
  unfold av.e5
  apply List.mem_map_of_mem
  exact List.mem_range.mpr (by omega)
 have hνmemTrace:
   (am.bD.ah Q (am.bz.take (r+1))).aL Q∈
    av.e5 Q am.bD am.bz:=by
  unfold av.e5
  apply List.mem_map_of_mem
  exact List.mem_range.mpr (by omega)
 have hμmem:
   (am.bD.ah Q (am.bz.take r)).aL Q∈
    am.mY:=by
  rw [htrace]
  exact hμmemTrace
 have hνmem:
   (am.bD.ah Q (am.bz.take (r+1))).aL Q∈
    am.mY:=by
  rw [htrace]
  exact hνmemTrace
 let μ:=(am.bD.ah Q (am.bz.take r)).aL Q
 let ν:=
  (am.bD.ah Q (am.bz.take (r+1))).aL Q
 have hμdata:=hslopes μ (by simpa [μ] using hμmem)
 have hνdata:=hslopes ν (by simpa [ν] using hνmem)
 have htake:am.bz.take (r+1)=
   am.bz.take r++[g]:=by
  rw [←hget]
  simpa only [List.concat_eq_append] using (List.take_concat_get hr).symm
 have hνμ:ν=(2:ℚ)^g*μ-1:=by
  calc
   ν=(am.bD.ah Q
     (am.bz.take r++[g])).aL Q:=by
      rw [←htake]
   _=((am.bD.ah Q (am.bz.take r)).ah
     Q [g]).aL Q:=by rw [ac.cO]
   _=((am.bD.ah Q
     (am.bz.take r)).ay Q g).aL Q:=rfl
   _=(2:ℚ)^g*μ-1:=by
    rw [ac.bE Q hQ]
 have hμlower:(1:ℚ)/am.q<=μ:=by
  have hdenpos:(0:ℚ)< μ.den:=by positivity
  have hnumone:(1:ℚ)<=μ.num:=by
   exact_mod_cast (show (1:ℤ)<=μ.num by
    exact (Int.add_one_le_iff).2 (Rat.num_pos.mpr hμdata.1.1))
  calc
   (1:ℚ)/am.q=1/μ.den:=by rw [hμdata.2.1]
   _<=(μ.num:ℚ)/μ.den:=
    (div_le_div_iff_of_pos_right hdenpos).2 hnumone
   _=μ:=Rat.num_div_den μ
 have hpowμ:(2:ℚ)^g*μ< 2:=by
  rw [hνμ] at hνdata
  linarith [hνdata.1.2]
 have hqpos:(0:ℚ)< am.q:=by positivity
 have hpowdiv:(2:ℚ)^g/am.q< 2:=by
  calc
   (2:ℚ)^g/am.q=(2:ℚ)^g*(1/am.q):=by ring
   _<=(2:ℚ)^g*μ:=
    mul_le_mul_of_nonneg_left hμlower (by positivity)
   _< 2:=hpowμ
 have hpowltRat:(2:ℚ)^g< 2*am.q:=
  (div_lt_iff₀ hqpos).1 hpowdiv
 have hpowltReal:(2:ℝ)^g< 2*(am.q:ℝ):=by
  exact_mod_cast hpowltRat
 have hrpow:Real.rpow 2
   ((am.span:ℝ)/am.cS)<=(2:ℝ)^g:=by
  calc
   Real.rpow 2 ((am.span:ℝ)/am.cS)<=
     Real.rpow 2 (g:ℝ):=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) havg
   _=(2:ℝ)^g:=Real.rpow_natCast 2 g
 nlinarith
private theorem f9 (a6:al)
  (b0:ℕ) (words:List al):
  b3 a6 b0 words++
   dy a6 b0 words=words:=by
 induction words with
 | nil=> rfl
 | cons block rest ih=>
   simp only [b3,dy]
   split_ifs with h
   ·simpa using congrArg (List.cons block) ih
   ·simp
private theorem ik
  (a6:al) (b0 cap:ℕ) (words:List al)
  (hcap:∀ block∈words,al.span block<=cap)
  (hremainder:al.span a6<=cap):
  al.span (dy a6 b0 words).flatten+
    al.span a6<=b0+cap:=by
 induction words with
 | nil=>
   simpa [dy,al.span] using
    (hremainder.trans (Nat.le_add_left cap b0))
 | cons block rest ih=>
   have hblock:al.span block<=cap:=hcap block (by simp)
   have hrest:∀ aU∈rest,al.span aU<=cap:=by
    intro aU dd
    exact hcap aU (by simp [dd])
   simp only [dy]
   by_cases hsuffix:b0<=al.span (rest.flatten++a6)
   ·rw [if_pos hsuffix]
    exact ih hrest
   ·rw [if_neg hsuffix]
    simp only [List.flatten_cons,al.span,List.sum_append]
    change block.sum+rest.flatten.sum+a6.sum<=b0+cap
    change block.sum<=cap at hblock
    have hsuffix':rest.flatten.sum+a6.sum< b0:=by
     simp only [al.span,List.sum_append] at hsuffix
     omega
    omega
private theorem j5
  {alpha:Type} (p:alpha->Bool)
  (f:alpha->ℕ) (items:List alpha):
  ((items.filter p).map f).sum+
    ((items.filter fun x=> !p x).map f).sum=
   (items.map f).sum:=by
 induction items with
 | nil=> simp
 | cons x xs ih=>
   cases hx:p x<;> simp [hx]<;> omega
private theorem m6
  {alpha:Type} (p:alpha->Bool)
  (f:alpha->ℕ) (items:List alpha):
  ((items.filter p).map f).sum<=(items.map f).sum:=by
 induction items with
 | nil=> simp
 | cons x xs ih=>
   cases hx:p x<;> simp [hx]<;> omega
private theorem k7 {alpha:Type}
  (items:List alpha) (p q:alpha->Bool):
  (items.filter p).filter q=
   items.filter fun x=> q x && p x:=by
 induction items with
 | nil=> rfl
 | cons x xs ih=>
   cases hp:p x<;> cases hq:q x<;> simp [hp,hq,ih]
private theorem mF {alpha:Type}
  (items:List alpha) (p q:alpha->Bool)
  (h:∀ x∈items,p x=q x):
  items.filter p=items.filter q:=by
 induction items with
 | nil=> rfl
 | cons x xs ih=>
   have hx:=h x (by simp)
   have c9:∀ y∈xs,p y=q y:=by
    intro y hy
    exact h y (by simp [hy])
   simp only [List.filter_cons]
   rw [hx.symm]
   cases hp:p x<;> simp [ih c9]
private theorem kE (items:List al):
  al.span items.flatten=(items.map al.span).sum:=by
 induction items with
 | nil=> simp [al.span]
 | cons block rest ih=>
   simp only [List.flatten_cons,al.span,List.sum_append,List.map_cons,
    List.sum_cons]
   simp only [al.span] at ih
   omega
private theorem dt (bK:ℕ)
  (words:List al) (block:aM)
  (hblock:block∈a0 bK words):
  ∃ aJ fj:List al,
   words=aJ++block.bz::fj/\
    block.bK=bK+aJ.flatten.length:=by
 induction words generalizing bK with
 | nil=> simp [a0] at hblock
 | cons aU rest ih=>
   simp only [a0,List.mem_cons] at hblock
   rcases hblock with rfl | hblock
   ·exact ⟨[],rest,by simp⟩
   ·rcases ih (bK+aU.length) hblock with
     ⟨aJ,fj,hrest,hoffset⟩
    refine ⟨aU::aJ,fj,?_,?_⟩
    ·simp [hrest]
    ·simp only [List.flatten_cons,List.length_append]
     omega
private theorem ja (bK:ℕ)
  (words:List al) (block:aM)
  (hblock:block∈a0 bK words):
  bK<=block.bK:=by
 rcases dt bK words block hblock with
  ⟨aJ,_after,_hwords,hoffset⟩
 omega
private theorem kZ (bK:ℕ)
  (words:List al) (hne:∀ aU∈words,aU≠[]):
  (a0 bK words).Nodup:=by
 induction words generalizing bK with
 | nil=> simp [a0]
 | cons aU rest ih=>
   simp only [a0,List.nodup_cons]
   constructor
   ·intro hmem
    have hlower:=ja
     (bK+aU.length) rest ⟨bK,aU⟩ hmem
    have dd:aU≠[]:=hne aU (by simp)
    have hlength:0< aU.length:=List.length_pos_iff.mpr dd
    change bK+aU.length<=bK at hlower
    omega
   ·apply ih
    intro tail c9
    exact hne tail (by simp [c9])
private theorem fC
  (am:av) (words:List al)
  (a6:al)
  (hconcat:words.flatten++a6=am.bz)
  (block:aM)
  (hblock:block∈a0 0 words):
  aM.gU am block:=by
 rcases dt 0 words block hblock with
  ⟨aJ,fj,hwords,hoffset⟩
 have hsource:am.bz=
   aJ.flatten++block.bz++fj.flatten++a6:=by
  calc
   am.bz=words.flatten++a6:=hconcat.symm
   _=(aJ++block.bz::fj).flatten++a6:=by rw [hwords]
   _=aJ.flatten++block.bz++fj.flatten++a6:=by
    simp only [List.flatten_append,List.flatten_cons,List.append_assoc]
 constructor
 ·have hlength:=congrArg List.length hsource
  simp only [List.length_append] at hlength
  omega
 ·rw [hsource,hoffset]
  simp
private theorem ij
  (a6:al) (b0:ℕ) (words:List al)
  (hspan:al.span (words.flatten++a6)< b0):
  b3 a6 b0 words=[]:=by
 cases words with
 | nil=> rfl
 | cons aU rest=>
   have hsuffix:al.span (rest.flatten++a6)< b0:=by
    simp only [List.flatten_cons,al.span,List.sum_append] at hspan ⊢
    omega
   simp [b3,Nat.not_le.mpr hsuffix]
private theorem jS
  (source initial a6:al) (b0:ℕ)
  (words:List al)
  (hsource:initial++words.flatten++a6=source):
  a0 initial.length
    (b3 a6 b0 words)=
   (a0 initial.length words).filter fun block=>
    b0<=al.span
     (source.drop (block.bK+block.bz.length)):=by
 induction words generalizing initial with
 | nil=> simp [b3,a0]
 | cons aU rest ih=>
   have hsourceTail:
     (initial++aU)++rest.flatten++a6=source:=by
    simpa [List.append_assoc] using hsource
   have hsuffix:
     source.drop (initial.length+aU.length)=
      rest.flatten++a6:=by
    rw [←hsource]
    simp [List.append_assoc]
   have c9:=ih (initial++aU) hsourceTail
   have htail':
     a0 (initial.length+aU.length)
       (b3 a6 b0 rest)=
      (a0 (initial.length+aU.length) rest).filter
       fun block=>
        b0<=al.span
         (source.drop (block.bK+block.bz.length)):=by
    simpa [List.length_append] using c9
   by_cases hforward:
     b0<=al.span (rest.flatten++a6)
   ·have hhead:
      b0<=al.span
       (source.drop (initial.length+aU.length)):=by
     rw [hsuffix]
     exact hforward
    simp [b3,a0,hforward,hhead,
     htail']
   ·have hforwardLt:
      al.span (rest.flatten++a6)< b0:=
     Nat.lt_of_not_ge hforward
    have hrestNil:=ij a6
     b0 rest hforwardLt
    have hhead:¬ b0<=al.span
      (source.drop (initial.length+aU.length)):=by
     rw [hsuffix]
     exact hforward
    have htailFilter:
      ((a0 (initial.length+aU.length) rest).filter
       fun block=>
        b0<=al.span
         (source.drop (block.bK+block.bz.length)))=[]:=by
     rw [←htail']
     simp [hrestNil,a0]
    simp [b3,a0,hforward,hhead,
     htailFilter]
private theorem g3
  (am:av) (B:ℝ) (ell Z b0:ℕ)
  (hbound:0< Nat.ceil (B*ell)):
  dw am B ell Z b0=
   fw am B ell Z b0:=by
 let bn:=
  al.dH am.bz (Nat.ceil (B*ell))
 have cu:=al.ho am.bz
  (Nat.ceil (B*ell)) hbound
 change bn.Valid am.bz (Nat.ceil (B*ell)) at cu
 rcases cu with ⟨hconcat,_hgreedy,_hremainder⟩
 have hsource:
   []++bn.dk.flatten++bn.a6=
    am.bz:=by
  simpa using hconcat
 have hforward:=jS am.bz []
  bn.a6 b0 bn.dk hsource
 have hforward':
   a0 0
     (b3 bn.a6 b0
      bn.dk)=
    (a0 0 bn.dk).filter fun block=>
     b0<=al.span
      (am.bz.drop (block.bK+block.bz.length)):=by
  simpa using hforward
 unfold dw fw
 change
  ((a0 0
    (b3 bn.a6 b0
     bn.dk)).filter fun block=>
   decide (Z*block.bz.length<=4*block.span))=
  ((a0 0 bn.dk).filter fun block=>
   decide (Z*block.bz.length<=4*block.span/\
    block.bK+block.bz.length<=am.bz.length/\
    b0<=al.span
     (am.bz.drop (block.bK+block.bz.length))))
 rw [hforward',k7]
 apply mF
 intro block hblock
 have hlength:=(fC am
  bn.dk bn.a6 hconcat block hblock).1
 simp [hlength]
private theorem kp (aU:al):
  al.dH aU 0=⟨[],aU⟩:=by
 cases aU<;> simp [al.dH,al.dV]
theorem gS
  (am:av) (B:ℝ) (ell Z b0:ℕ):
  dw am B ell Z b0=
   fw am B ell Z b0:=by
 by_cases hbound:0< Nat.ceil (B*ell)
 ·exact g3 am B ell Z b0 hbound
 ·have hzero:Nat.ceil (B*ell)=0:=Nat.eq_zero_of_not_pos hbound
  simp [dw,fw,hzero,kp,
   b3,a0]
private theorem iD (bK:ℕ)
  (words:List al) (p:al->Bool):
  (((a0 bK words).filter fun block=> p block.bz).map
    aM.span).sum=
   (((words.filter p).map al.span).sum):=by
 induction words generalizing bK with
 | nil=> simp [a0]
 | cons aU rest ih=>
   cases hp:p aU<;>
    simp [a0,hp,aM.span,ih]
private theorem l7 (bound ell:ℕ) (block:al)
  (hgreedy:al.et bound block)
  (hgap:∀ g∈block,g<=ell):
  al.span block<=bound+ell:=by
 have hne:block≠[]:=hgreedy.1
 have hlength:0< block.length:=List.length_pos_iff.mpr hne
 have hprefix:=hgreedy.2.2 (block.length-1) (by omega)
 have hprefix':block.dropLast.sum< bound:=by
  simpa [al.dX,List.dropLast_eq_take] using hprefix
 have hlast:block.getLast hne<=ell:=
  hgap (block.getLast hne) (List.getLast_mem hne)
 have hsplit:=congrArg List.sum (List.dropLast_append_getLast hne)
 simp only [List.sum_append,List.sum_singleton] at hsplit
 change block.sum<=bound+ell
 omega
private theorem mx
  (words:List al) (a6:al) (b0 cap Z totalLength totalSpan:ℕ)
  (hcap:∀ block∈words,al.span block<=cap)
  (hremainder:al.span a6<=cap)
  (hlength:words.flatten.length+a6.length=totalLength)
  (hspan:al.span words.flatten+al.span a6=totalSpan)
  (hmean:Z*totalLength<=totalSpan)
  (hlarge:4*(b0+cap)<=totalSpan):
  totalSpan<=2*
   (((b3 a6 b0 words).filter fun block=>
    decide (Z*block.length<=4*al.span block)).map al.span).sum:=by
 let dv:=b3 a6 b0 words
 let discarded:=dy a6 b0 words
 let low:=dv.filter fun block=>
  decide (Z*block.length<=4*al.span block)
 let bad:=dv.filter fun block=>
  !decide (Z*block.length<=4*al.span block)
 have hpartition:=f9 a6 b0 words
 change dv++discarded=words at hpartition
 have heligibleMem:∀ block∈dv,block∈words:=by
  intro block hblock
  rw [←hpartition]
  exact List.mem_append.mpr (Or.inl hblock)
 have hdiscardCap:∀ block∈discarded,al.span block<=cap:=by
  intro block hblock
  exact hcap block (by
   rw [←hpartition]
   exact List.mem_append.mpr (Or.inr hblock))
 have c9:al.span discarded.flatten+al.span a6<=
   b0+cap:=by
  simpa [discarded] using
   (ik a6 b0 cap words hcap hremainder)
 have htailFour:4*(al.span discarded.flatten+al.span a6)<=
   totalSpan:=
  (Nat.mul_le_mul_left 4 c9).trans hlarge
 have hbadPoint:∀ block∈bad,
   4*al.span block<=Z*block.length:=by
  intro block hblock
  have hnot:¬ Z*block.length<=4*al.span block:=by
   have hp:=(List.mem_filter.mp hblock).2
   simpa using hp
  omega
 have hbadScaled:4*((bad.map al.span).sum)<=
   Z*((bad.map List.length).sum):=by
  calc
   4*((bad.map al.span).sum)=
     (bad.map fun block=> 4*al.span block).sum:=by
      rw [List.sum_map_mul_left]
   _<=(bad.map fun block=> Z*block.length).sum:=
    List.sum_le_sum hbadPoint
   _=Z*((bad.map List.length).sum):=by
    rw [List.sum_map_mul_left]
 have hbadLength:(bad.map List.length).sum<=totalLength:=by
  calc
   (bad.map List.length).sum<=(dv.map List.length).sum:=
    m6
     (fun block=> !decide (Z*block.length<=4*al.span block))
     List.length dv
   _<=(words.map List.length).sum:=by
    rw [←List.length_flatten,←List.length_flatten]
    have hsub:dv.flatten.length<=words.flatten.length:=by
     rw [←hpartition,List.flatten_append,List.length_append]
     omega
    exact hsub
   _<=totalLength:=by
    rw [←List.length_flatten]
    omega
 have hbadFour:4*(bad.map al.span).sum<=totalSpan:=by
  calc
   4*(bad.map al.span).sum<=Z*(bad.map List.length).sum:=hbadScaled
   _<=Z*totalLength:=Nat.mul_le_mul_left Z hbadLength
   _<=totalSpan:=hmean
 have heligibleSplit:
   (low.map al.span).sum+(bad.map al.span).sum=
    (dv.map al.span).sum:=by
  exact j5
   (fun block=> decide (Z*block.length<=4*al.span block))
   al.span dv
 have htotalSplit:totalSpan=
   (dv.map al.span).sum+al.span discarded.flatten+
    al.span a6:=by
  calc
   totalSpan=al.span words.flatten+al.span a6:=hspan.symm
   _=al.span (dv.flatten++discarded.flatten)+
     al.span a6:=by
    rw [←List.flatten_append,hpartition]
   _=al.span dv.flatten+al.span discarded.flatten+
     al.span a6:=by
    simp [al.span]
   _=(dv.map al.span).sum+al.span discarded.flatten+
     al.span a6:=by rw [kE]
 change totalSpan<=2*(low.map al.span).sum
 omega
theorem nq (Q:ℕ) (B:ℝ) (hB:2< B)
  (am:av) (_hsegment:am.Valid Q)
  (ell Z b0:ℕ) (hell:0< ell) (_hZ:0< Z)
  (hgap:∀ g∈am.bz,g<=ell)
  (hmean:Z*am.cS<=am.span/\
   am.span< 2*Z*am.cS)
  (hlarge:4*(b0+Nat.ceil ((B+1)*ell))<=am.span)
  (y:ℝ) (hy0:0<=y) (hy:y<=16*am.span):
  ∃ blocks:List aM,
   l0 am B ell Z b0 blocks/\
   blocks.Nodup/\
   (∀ block∈blocks,0<=aV y blocks block)/\
   (∀ block∈blocks,
    aV y blocks block<=
     32*Nat.ceil ((B+1)*ell))/\
   (blocks.map (fun block=> aV y blocks block)).sum=y:=by
 let bound:=Nat.ceil (B*ell)
 let cap:=Nat.ceil ((B+1)*ell)
 let bn:=al.dH am.bz bound
 let dv:=b3 bn.a6 b0
  bn.dk
 let discarded:=dy bn.a6 b0
  bn.dk
 let blocks:=
  (a0 0 dv).filter fun block=>
   Z*block.bz.length<=4*block.span
 have hboundPos:0< bound:=by
  apply Nat.ceil_pos.mpr
  have hBpos:0< B:=lt_trans (by norm_num) hB
  positivity
 have hcapEq:cap=bound+ell:=by
  dsimp [cap,bound]
  rw [show (B+1)*(ell:ℝ)=B*ell+ell by ring]
  exact Nat.ceil_add_natCast (by positivity) ell
 have hcapPos:0< cap:=by omega
 have cu:=al.ho am.bz bound hboundPos
 change bn.Valid am.bz bound at cu
 rcases cu with ⟨hconcat,hgreedy,hremainder⟩
 have hcompletedGap:∀ aU∈bn.dk,
   ∀ g∈aU,g<=ell:=by
  intro aU dd g hg
  apply hgap g
  rw [←hconcat]
  exact List.mem_append.mpr (Or.inl
   (List.mem_flatten.mpr ⟨aU,dd,hg⟩))
 have hcompletedCap:∀ aU∈bn.dk,
   al.span aU<=cap:=by
  intro aU dd
  have hadd:=l7 bound ell aU
   (hgreedy aU dd) (hcompletedGap aU dd)
  simpa [hcapEq] using hadd
 have hremainderCap:al.span bn.a6<=cap:=by
  omega
 have hlengthRaw:=congrArg List.length hconcat
 have hlength:bn.dk.flatten.length+
   bn.a6.length=am.cS:=by
  simpa [av.cS] using hlengthRaw
 have hspanRaw:=congrArg List.sum hconcat
 have hspan:al.span bn.dk.flatten+
   al.span bn.a6=am.span:=by
  simpa [av.span,al.span] using hspanRaw
 have hcoverWords:=mx bn.dk
  bn.a6 b0 cap Z am.cS am.span
  hcompletedCap hremainderCap hlength hspan hmean.1 (by
   simpa [cap] using hlarge)
 have hpartition:=f9 bn.a6
  b0 bn.dk
 change dv++discarded=bn.dk at hpartition
 have heligibleMem:∀ aU∈dv,aU∈bn.dk:=by
  intro aU dd
  rw [←hpartition]
  exact List.mem_append.mpr (Or.inl dd)
 have heligibleGreedy:∀ aU∈dv,
   al.et bound aU:=by
  intro aU dd
  exact hgreedy aU (heligibleMem aU dd)
 have heligibleNonempty:∀ aU∈dv,aU≠[]:=by
  intro aU dd
  exact (heligibleGreedy aU dd).1
 have heligibleConcat:
   dv.flatten++(discarded.flatten++bn.a6)=
    am.bz:=by
  calc
   dv.flatten++(discarded.flatten++bn.a6)=
     (dv++discarded).flatten++bn.a6:=by
      simp [List.flatten_append,List.append_assoc]
   _=bn.dk.flatten++bn.a6:=by
    rw [hpartition]
   _=am.bz:=hconcat
 have hblocksNodup:blocks.Nodup:=by
  dsimp [blocks]
  exact (kZ 0 dv heligibleNonempty).filter _
 have hblocksSpan:(blocks.map aM.span).sum=
   (((dv.filter fun aU=>
    decide (Z*aU.length<=4*al.span aU)).map
     al.span).sum):=by
  dsimp [blocks]
  exact iD 0 dv
   (fun aU=> decide (Z*aU.length<=4*al.span aU))
 have hcover:am.span<=2*(blocks.map aM.span).sum:=by
  rw [hblocksSpan]
  exact hcoverWords
 have hsegmentSpanPos:0< am.span:=by omega
 have hsumPos:0< (blocks.map aM.span).sum:=by omega
 have cn:blocks=dw am B ell Z b0:=by
  rfl
 have hblockData:∀ block∈blocks,
   aM.gU am block/\
    al.et bound block.bz/\
    Z*block.bz.length<=4*block.span:=by
  intro block hblock
  have hmem:=List.mem_filter.mp hblock
  have hlow:Z*block.bz.length<=4*block.span:=by
   simpa using hmem.2
  have hoccurs:=fC am dv
   (discarded.flatten++bn.a6) heligibleConcat block hmem.1
  rcases dt 0 dv block hmem.1 with
   ⟨aJ,fj,hwords,_hoffset⟩
  have dd:block.bz∈dv:=by
   rw [hwords]
   simp
  exact ⟨hoccurs,heligibleGreedy block.bz dd,hlow⟩
 have hcoverCertificate:l0 am B ell Z b0 blocks:=by
  exact ⟨cn,hblockData,hcover⟩
 have hdenPos:(0:ℝ)< (blocks.map aM.span).sum:=by
  exact_mod_cast hsumPos
 have hcoverReal:(am.span:ℝ)<=
   2*((blocks.map aM.span).sum:ℝ):=by
  exact_mod_cast hcover
 have hyDen:y<=32*((blocks.map aM.span).sum:ℝ):=by
  nlinarith
 have hweightNonneg:∀ block∈blocks,
   0<=aV y blocks block:=by
  intro block _hblock
  unfold aV
  exact div_nonneg (mul_nonneg hy0 (by positivity)) hdenPos.le
 have hweightUpper:∀ block∈blocks,
   aV y blocks block<=(32:ℝ)*cap:=by
  intro block hblock
  have hmem:=List.mem_filter.mp hblock
  rcases dt 0 dv block hmem.1 with
   ⟨aJ,fj,hwords,_hoffset⟩
  have dd:block.bz∈dv:=by
   rw [hwords]
   simp
  have hblockCap:block.span<=cap:=
   hcompletedCap block.bz (heligibleMem block.bz dd)
  unfold aV
  have hfirst:
    y*(block.span:ℝ)/
      ((blocks.map aM.span).sum:ℝ)<=
     32*(block.span:ℝ):=by
   apply (div_le_iff₀ hdenPos).2
   have hmul:=mul_le_mul_of_nonneg_right hyDen
    (show (0:ℝ)<=block.span by positivity)
   nlinarith
  exact hfirst.trans (by exact_mod_cast
   (Nat.mul_le_mul_left 32 hblockCap))
 have hcastSpan:
   (blocks.map (fun block=> (block.span:ℝ))).sum=
    ((blocks.map aM.span).sum:ℝ):=by
  induction blocks with
  | nil=> simp
  | cons block rest ih=> simp [ih]
 have hsumWeights:
   (blocks.map (fun block=>
    aV y blocks block)).sum=y:=by
  change
   (blocks.map (fun block=>
    y*(block.span:ℝ)/
     ((blocks.map aM.span).sum:ℝ))).sum=y
  calc
   _=(blocks.map (fun block=>
     (y/((blocks.map aM.span).sum:ℝ))*
      (block.span:ℝ))).sum:=by
      apply congrArg List.sum
      apply List.map_congr_left
      intro block _hblock
      ring
   _=(y/((blocks.map aM.span).sum:ℝ))*
     (blocks.map (fun block=> (block.span:ℝ))).sum:=by
      rw [List.sum_map_mul_left]
   _=(y/((blocks.map aM.span).sum:ℝ))*
     ((blocks.map aM.span).sum:ℝ):=by rw [hcastSpan]
   _=y:=by field_simp
 refine ⟨blocks,hcoverCertificate,hblocksNodup,hweightNonneg,?_,
  hsumWeights⟩
 simpa [cap] using hweightUpper
private def dl (n:ℕ):
  Function.Embedding (Fin (n-1)) (Fin (n+1)):=
 (Fin.succEmb (n-1)).trans
  (Fin.castLEEmb (Nat.add_le_add_right (Nat.sub_le n 1) 1))
private theorem jv (n:ℕ) (hn:0< n)
  (s:Finset (Fin (n-1))):
  ((compositionAsSetEquiv n).symm s).length=s.card+1:=by
 let d:=(compositionAsSetEquiv n).symm s
 have hboundaries:
   d.boundaries=
    insert 0 (insert (Fin.last n) (s.map (dl n))):=by
  ext i
  dsimp [d,compositionAsSetEquiv]
  change i∈({i:Fin (n+1) | i=0\/i=Fin.last n\/
   ∃ j:Fin (n-1),∃ _hj:j∈s,i.val=j.val+1}:Set _).toFinset↔_
  simp only [Set.mem_toFinset,Set.mem_ofPred_eq,Finset.mem_insert,Finset.mem_map]
  constructor
  ·rintro (rfl | rfl | ⟨j,hj,hv⟩)
   ·exact Or.inl rfl
   ·exact Or.inr (Or.inl rfl)
   ·right
    right
    exact ⟨j,hj,by
     apply Fin.ext
     simpa [dl] using hv.symm⟩
  ·rintro (rfl | rfl | ⟨j,hj,hv⟩)
   ·exact Or.inl rfl
   ·exact Or.inr (Or.inl rfl)
   ·right
    right
    exact ⟨j,hj,by
     have hval:=congrArg Fin.val hv
     simpa [dl] using hval.symm⟩
 rw [CompositionAsSet.length,hboundaries]
 have hzero:
   (0:Fin (n+1))∉s.map (dl n):=by
  simp only [Finset.mem_map]
  rintro ⟨j,_hj,h⟩
  have hval:=congrArg Fin.val h
  simp [dl] at hval
 have hlast:
   Fin.last n∉s.map (dl n):=by
  simp only [Finset.mem_map]
  rintro ⟨j,_hj,h⟩
  have hval:=congrArg Fin.val h
  simp [dl] at hval
  omega
 have hzeroLast:(0:Fin (n+1))≠Fin.last n:=by
  intro h
  have hval:=congrArg Fin.val h
  simp at hval
  omega
 rw [Finset.card_insert_of_notMem]
 ·rw [Finset.card_insert_of_notMem hlast,Finset.card_map]
  omega
 ·simp [hzero,hzeroLast]
private def g7 {n:ℕ} (c:Composition n):
  Finset (Fin (n-1)):=
 (compositionAsSetEquiv n) ((compositionEquiv n) c)
private theorem mJ {n:ℕ} (hn:0< n)
  (c:Composition n):
  (g7 c).card=c.length-1:=by
 let s:=g7 c
 have hinv:(compositionAsSetEquiv n).symm s=(compositionEquiv n) c:=by
  exact (compositionAsSetEquiv n).symm_apply_apply ((compositionEquiv n) c)
 have hleft:=jv n hn s
 rw [hinv] at hleft
 have hleft':c.length=s.card+1:=by
  simpa [compositionEquiv] using hleft
 change s.card=c.length-1
 omega
private theorem ls {n:ℕ}:
  Function.Injective (g7:Composition n->Finset (Fin (n-1))):=by
 exact ((compositionEquiv n).trans (compositionAsSetEquiv n)).injective
private def jg (H rMax:ℕ):Finset (Finset (Fin H)):=
 (Finset.Icc 1 rMax).biUnion fun r↦
  (Finset.univ:Finset (Fin H)).powersetCard (r-1)
private theorem nb (H rMax:ℕ):
  (jg H rMax).card=
   ∑ r∈Finset.Icc 1 rMax,Nat.choose H (r-1):=by
 have hdisjoint:
   ((Finset.Icc 1 rMax:Finset ℕ):Set ℕ).PairwiseDisjoint
    (fun r↦(Finset.univ:Finset (Fin H)).powersetCard (r-1)):=by
  intro r hr t ht hrt
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro s hsr hst
  have hrcard:=(Finset.mem_powersetCard.mp hsr).2
  have htcard:=(Finset.mem_powersetCard.mp hst).2
  have hrone:1<=r:=(Finset.mem_Icc.mp hr).1
  have htone:1<=t:=(Finset.mem_Icc.mp ht).1
  apply hrt
  omega
 rw [jg,Finset.card_biUnion hdisjoint]
 apply Finset.sum_congr rfl
 intro r _hr
 rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
private def jI (H:ℕ) (w:al)
  (hpos:w.cb) (hspan:w.span<=H):Composition (H+1) where
 blocks:=w++[H+1-w.span]
 blocks_pos:=by
  intro g hg
  rw [List.mem_append] at hg
  rcases hg with hg | hg
  ·exact hpos g hg
  ·simp only [List.mem_singleton] at hg
   subst g
   omega
 blocks_sum:=by
  change w.sum<=H at hspan
  change (w++[H+1-w.sum]).sum=H+1
  simp only [List.sum_append,List.sum_singleton]
  omega
private theorem kW (H:ℕ):
  Set.InjOn
   (fun x:{w:al//w.cb/\w.span<=H}↦
    jI H x.1 x.2.1 x.2.2)
   Set.univ:=by
 intro u _hu v _hv huv
 apply Subtype.ext
 have hblocks:=congrArg Composition.blocks huv
 have hdrop:=congrArg List.dropLast hblocks
 simpa [jI] using hdrop
private def cq (B:ℝ) (D:ℕ):ℕ:=
 Nat.ceil ((B+1)*Nat.ceil (Real.logb 2 (4*D)))
private theorem fQ {D Z:ℕ} {B:ℝ}
  {sigma:bM} (hsigma:sigma∈aR D Z B):
  sigma.bz.cb:=by
 exact hsigma.1.2.2.2.2
private theorem d0 {D Z:ℕ} {B:ℝ}
  {sigma:bM} (hsigma:sigma∈aR D Z B):
  sigma.bz.span<=cq B D:=by
 have hheight:(sigma.h:ℝ)<=
   (B+1)*Nat.ceil (Real.logb 2 (4*D)):=hsigma.2.2.2.2.1
 have hceil:
   (B+1)*Nat.ceil (Real.logb 2 (4*D))<=
    (cq B D:ℝ):=by
  exact Nat.le_ceil _
 have hnat:sigma.h<=cq B D:=by
  exact_mod_cast hheight.trans hceil
 simpa [bM.Valid] using
  (show sigma.bz.span<=cq B D by
   rw [←hsigma.1.2.2.1]
   exact hnat)
private def dP {D Z:ℕ} {B:ℝ}
  (sigma:{sigma:bM//sigma∈aR D Z B}):
  Composition (cq B D+1):=
 jI (cq B D) sigma.1.bz
  (fQ sigma.2)
  (d0 sigma.2)
private def kK {D Z:ℕ} {B:ℝ}
  (sigma:{sigma:bM//sigma∈aR D Z B}):
  Finset (Fin (cq B D)):=
 g7 (dP sigma)
private theorem lr {D Z:ℕ} {B:ℝ}:
  Function.Injective
   (kK (D:=D) (Z:=Z) (B:=B)):=by
 intro sigma tau heq
 have hcompositions:
   dP sigma=dP tau:=by
  apply ls
  exact heq
 let wsigma:{w:al//w.cb/\w.span<=cq B D}:=
  ⟨sigma.1.bz,fQ sigma.2,
   d0 sigma.2⟩
 let wtau:{w:al//w.cb/\w.span<=cq B D}:=
  ⟨tau.1.bz,fQ tau.2,
   d0 tau.2⟩
 have hwords:wsigma=wtau:=
  kW (cq B D)
   (Set.mem_univ wsigma) (Set.mem_univ wtau) hcompositions
 have hgaps:sigma.1.bz=tau.1.bz:=congrArg Subtype.val hwords
 apply Subtype.ext
 apply bM.ext
 ·exact sigma.2.2.1.trans tau.2.2.1.symm
 ·exact sigma.2.2.2.1.trans tau.2.2.2.1.symm
 ·rw [sigma.2.1.2.2.1,tau.2.1.2.2.1,hgaps]
 ·rw [sigma.2.1.2.2.2.1,tau.2.1.2.2.2.1,hgaps]
 ·exact hgaps
private theorem kG (B cBand:ℝ)
  (hB:2< B) (hcBand:0< cBand):
  ∀ᶠ Z:ℕ in atTop,∀ D:ℕ,
   cBand*(2:ℝ)^Z<=D->Z<=cq B D:=by
 have hpowers:
   ∀ᶠ n:ℕ in atTop,(1/cBand:ℝ)<=(2:ℝ)^n:=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)< 2)).eventually_ge_atTop _
 obtain ⟨N,hN⟩:=eventually_atTop.mp hpowers
 filter_upwards [eventually_ge_atTop (max (2*N) 2)] with Z hZ
 intro D hD
 have hNhalf:N<=Z/2:=by omega
 have honeDiv:(1/cBand:ℝ)<=(2:ℝ)^(Z/2):=
  (hN N le_rfl).trans (pow_le_pow_right₀ (by norm_num) hNhalf)
 have hone:(1:ℝ)<=cBand*(2:ℝ)^(Z/2):=by
  have:=mul_le_mul_of_nonneg_left honeDiv hcBand.le
  field_simp at this
  exact this
 have hhalfD:(2:ℝ)^(Z/2)<=D:=by
  calc
   (2:ℝ)^(Z/2)<=
     (cBand*(2:ℝ)^(Z/2))*(2:ℝ)^(Z/2):=by
      calc
       (2:ℝ)^(Z/2)=1*(2:ℝ)^(Z/2):=by ring
       _<=(cBand*(2:ℝ)^(Z/2))*(2:ℝ)^(Z/2):=
        mul_le_mul_of_nonneg_right hone (by positivity)
   _=cBand*(2:ℝ)^(2*(Z/2)):=by
    rw [show 2*(Z/2)=Z/2+Z/2 by omega,pow_add]
    ring
   _<=cBand*(2:ℝ)^Z:=by
    exact mul_le_mul_of_nonneg_left
     (pow_le_pow_right₀ (by norm_num) (by omega)) hcBand.le
   _<=D:=hD
 have hDpos:(0:ℝ)< D:=lt_of_lt_of_le (by positivity) hhalfD
 have hlogD:((Z/2:ℕ):ℝ)<=Real.logb 2 (D:ℝ):=by
  rw [Real.le_logb_iff_rpow_le (by norm_num:(1:ℝ)< 2) hDpos]
  simpa [Real.rpow_natCast] using hhalfD
 have hlog4D:((Z/2:ℕ):ℝ)<=Real.logb 2 (4*D):=by
  have hDle:(D:ℝ)<=4*D:=by nlinarith [hDpos]
  exact hlogD.trans
   (Real.logb_le_logb_of_le (by norm_num:(1:ℝ)< 2) hDpos hDle)
 let ell:=Nat.ceil (Real.logb 2 (4*D))
 have hhalfEll:Z/2<=ell:=by
  have hhalfEllReal:((Z/2:ℕ):ℝ)<=(ell:ℝ):=by
   simpa [ell] using hlog4D.trans (Nat.le_ceil (Real.logb 2 (4*D)))
  exact_mod_cast hhalfEllReal
 have hellPos:0< ell:=by
  have:1<=Z/2:=by omega
  omega
 have hthree:3*ell<=cq B D:=by
  have hceil:(B+1)*(ell:ℝ)<=(cq B D:ℝ):=by
   simpa [cq,ell] using
    (Nat.le_ceil ((B+1)*(ell:ℝ)))
  have hellReal:(0:ℝ)< ell:=by exact_mod_cast hellPos
  exact_mod_cast (show (3:ℝ)*ell<=cq B D by
   nlinarith)
 omega
private theorem mT {D Z:ℕ} {B:ℝ}
  (hZ:0< Z) (hZH:Z<=cq B D)
  (sigma:{sigma:bM//sigma∈aR D Z B}):
  kK sigma∈
   jg (cq B D)
    (Nat.floor ((5/(Z:ℝ))*(cq B D+1))):=by
 let H:=cq B D
 let rMax:=Nat.floor ((5/(Z:ℝ))*(H+1))
 have hHspan:sigma.1.h<=H:=by
  rw [sigma.2.1.2.2.1]
  exact d0 sigma.2
 have hZreal:(0:ℝ)< Z:=by exact_mod_cast hZ
 have hrbound:(sigma.1.r:ℝ)<=4*sigma.1.h/Z:=
  sigma.2.2.2.2.2.2
 have hscaled:(sigma.1.r:ℝ)*Z<=4*sigma.1.h:=by
  exact (le_div_iff₀ hZreal).mp hrbound
 have hrMaxReal:((sigma.1.r+1:ℕ):ℝ)<=
   (5/(Z:ℝ))*(H+1):=by
  have hZHreal:(Z:ℝ)<=H:=by exact_mod_cast hZH
  have hhreal:(sigma.1.h:ℝ)<=H:=by exact_mod_cast hHspan
  rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ hZreal]
  push_cast
  nlinarith
 have hrMaxNat:sigma.1.r+1<=rMax:=by
  exact Nat.le_floor hrMaxReal
 rw [jg,Finset.mem_biUnion]
 refine ⟨sigma.1.r+1,?_,?_⟩
 ·exact Finset.mem_Icc.mpr ⟨by omega,hrMaxNat⟩
 ·rw [Finset.mem_powersetCard]
  constructor
  ·exact Finset.subset_univ _
  ·have hcard:=mJ
     (show 0< H+1 by omega) (dP sigma)
   have hlength:(dP sigma).length=sigma.1.r+1:=by
    change (sigma.1.bz++[H+1-sigma.1.bz.span]).length=_
    simp [sigma.2.1.2.2.2.1]
   change (g7 (dP sigma)).card=_
   rw [hcard,hlength]
theorem my (B cBand:ℝ) (hB:2< B)
  (hcBand:0< cBand):
  ∃ Zstar:ℕ,∃ CB:ℝ,0< CB/\∀ D Z:ℕ,
   Zstar<=Z->cBand*(2:ℝ)^Z<=D->
   (aR D Z B).Finite/\
   ((aR D Z B).ncard:ℝ)<=
     CB*(Nat.ceil (Real.logb 2 (4*D)):ℝ)^3*
      Real.rpow 2
       ((B+1)*Nat.ceil (Real.logb 2 (4*D))*
        au (5/Z))/\
   ((aR D Z B).ncard:ℝ)*
     Nat.ceil (Real.logb 2 (4*D))<=Real.sqrt D:=by
 let CB:ℝ:=4*(B+3)^2
 have hCB:0< CB:=by
  dsimp [CB]
  positivity
 obtain ⟨Zheight,hheight⟩:=eventually_atTop.mp
  (kG B cBand hB hcBand)
 obtain ⟨Zquant,hquant⟩:=nh B cBand CB hB hcBand hCB
 refine ⟨max (max Zheight Zquant) 10,CB,hCB,?_⟩
 intro D Z hZ hD
 have hZten:10<=Z:=le_trans (le_max_right _ _) hZ
 have hZpos:0< Z:=by omega
 have hZH:Z<=cq B D:=
  hheight Z (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hZ)) D hD
 let ell:=Nat.ceil (Real.logb 2 (4*D))
 let H:=cq B D
 let alpha:ℝ:=5/Z
 let rMax:=Nat.floor (alpha*(H+1))
 have hHpos:0< H:=lt_of_lt_of_le hZpos hZH
 have hHtwo:2<=H+1:=by omega
 have halphaPos:0< alpha:=by
  dsimp [alpha]
  positivity
 have halphaHalf:alpha<=(1:ℝ)/2:=by
  dsimp [alpha]
  have hZreal:(10:ℝ)<=Z:=by exact_mod_cast hZten
  have hZrealPos:(0:ℝ)< Z:=by positivity
  rw [div_le_iff₀ hZrealPos]
  nlinarith
 have halphaNonneg:0<=alpha:=halphaPos.le
 have hargNonneg:0<=alpha*(H+1:ℝ):=by positivity
 have hrMax:(rMax:ℝ)<=alpha*(H+1):=by
  exact Nat.floor_le hargNonneg
 have hrMax':(rMax:ℝ)<=alpha*(((H+1:ℕ):ℝ)):=by
  simpa only [Nat.cast_add,Nat.cast_one] using hrMax
 have hcomposition:=
  gH (H+1) rMax alpha hHtwo halphaPos halphaHalf hrMax'
 let source:Set bM:=aR D Z B
 let lW:=kK (D:=D) (Z:=Z) (B:=B)
 let codes:=jg H rMax
 have hcodeMem (sigma:source):lW sigma∈codes:=by
  simpa [lW,codes,H,alpha,rMax] using
   (mT hZpos hZH sigma)
 have hcodeInjective:Function.Injective lW:=by
  simpa [lW] using
   (lr (D:=D) (Z:=Z) (B:=B))
 have himageFinite:(lW '' (Set.univ:Set source)).Finite:=by
  apply codes.finite_toSet.subset
  rintro y ⟨sigma,_hsigma,rfl⟩
  exact hcodeMem sigma
 have hunivFinite:(Set.univ:Set source).Finite:=
  himageFinite.of_finite_image (Set.injOn_univ.mpr hcodeInjective)
 let:Finite source:=Set.finite_univ_iff.mp hunivFinite
 let:Fintype source:=Fintype.ofFinite source
 have hcardNat:source.ncard<=codes.card:=by
  have hle:=Fintype.card_le_of_injective
   (fun sigma:source↦(⟨lW sigma,hcodeMem sigma⟩:codes))
   (fun _ _ h↦hcodeInjective (congrArg Subtype.val h))
  simpa [source,codes,Nat.card_eq_fintype_card] using hle
 have hcodesCard:codes.card=
   ∑ r∈Finset.Icc 1 rMax,Nat.choose H (r-1):=by
  simpa [codes] using nb H rMax
 have hcountComposition:(source.ncard:ℝ)<=
   ((H+1:ℕ):ℝ)^2*
    Real.rpow 2 (((H+1:ℕ):ℝ)*au alpha):=by
  calc
   (source.ncard:ℝ)<=codes.card:=by exact_mod_cast hcardNat
   _=(∑ r∈Finset.Icc 1 rMax,
     Nat.choose ((H+1)-1) (r-1):ℕ):=by
      rw [hcodesCard]
      simp only [Nat.add_sub_cancel]
   _<=((H+1:ℕ):ℝ)^2*
     Real.rpow 2 (((H+1:ℕ):ℝ)*au alpha):=
      hcomposition
 have hellPos:0< ell:=by
  by_contra hell
  have hellZero:ell=0:=Nat.eq_zero_of_not_pos hell
  have hHZero:H=0:=by simp [H,cq,ell,hellZero]
  omega
 have hellReal:(0:ℝ)< ell:=by exact_mod_cast hellPos
 have hheightLt:(H:ℝ)< (B+1)*ell+1:=by
  have hnonneg:0<=(B+1)*(ell:ℝ):=by positivity
  simpa [H,cq,ell] using Nat.ceil_lt_add_one hnonneg
 have hentropyEq:
   au alpha=Real.binEntropy alpha/Real.log 2:=by
  rw [au,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog,Real.logb]
  ring
 have hentropyNonneg:0<=au alpha:=by
  rw [hentropyEq]
  exact div_nonneg
   (Real.binEntropy_nonneg halphaNonneg (halphaHalf.trans (by norm_num)))
   (Real.log_nonneg (by norm_num))
 have hentropyOne:au alpha<=1:=by
  rw [hentropyEq]
  exact (div_le_one (Real.log_pos (by norm_num))).2 Real.binEntropy_le_log_two
 have hpoly:(((H+1:ℕ):ℝ)^2)<=
   (B+3)^2*(ell:ℝ)^2:=by
  have hlinear:((H+1:ℕ):ℝ)<=(B+3)*ell:=by
   push_cast
   have hellOne:(1:ℝ)<=ell:=by exact_mod_cast hellPos
   nlinarith
  simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hlinear 2
 have hexponent:(((H+1:ℕ):ℝ)*au alpha)<=
   (B+1)*ell*au alpha+2:=by
  have hHplus:(((H+1:ℕ):ℝ)<=(B+1)*ell+2):=by
   push_cast
   linarith
  nlinarith
 have hrpow:
   Real.rpow 2 (((H+1:ℕ):ℝ)*au alpha)<=
    4*Real.rpow 2 ((B+1)*ell*au alpha):=by
  calc
   Real.rpow 2 (((H+1:ℕ):ℝ)*au alpha)<=
     Real.rpow 2 ((B+1)*ell*au alpha+2):=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent
   _=4*Real.rpow 2 ((B+1)*ell*au alpha):=by
    change (2:ℝ)^((B+1)*ell*au alpha+2)=
     4*(2:ℝ)^((B+1)*ell*au alpha)
    rw [Real.rpow_add (by norm_num:(0:ℝ)< 2)]
    norm_num [Real.rpow_natCast]
    ring
 have hcount:((aR D Z B).ncard:ℝ)<=
   CB*(ell:ℝ)^3*
    Real.rpow 2 ((B+1)*ell*au alpha):=by
  have hrpowNonneg:
    0<=Real.rpow 2 ((B+1)*ell*au alpha):=
   Real.rpow_nonneg (by norm_num) _
  have hleftNonneg:(0:ℝ)<=(((H+1:ℕ):ℝ)^2):=by positivity
  calc
   ((aR D Z B).ncard:ℝ)=(source.ncard:ℝ):=rfl
   _<=(((H+1:ℕ):ℝ)^2)*
     Real.rpow 2 (((H+1:ℕ):ℝ)*au alpha):=
      hcountComposition
   _<=(((H+1:ℕ):ℝ)^2)*
     (4*Real.rpow 2 ((B+1)*ell*au alpha)):=
      mul_le_mul_of_nonneg_left hrpow hleftNonneg
   _<=((B+3)^2*(ell:ℝ)^2)*
     (4*Real.rpow 2 ((B+1)*ell*au alpha)):=by
      exact mul_le_mul_of_nonneg_right hpoly (by positivity)
   _<=CB*(ell:ℝ)^3*
     Real.rpow 2 ((B+1)*ell*au alpha):=by
      dsimp [CB]
      have hellOne:(1:ℝ)<=ell:=by exact_mod_cast hellPos
      have hepow:(ell:ℝ)^2<=ell^3:=by
       nlinarith [sq_nonneg (ell:ℝ)]
      calc
       (B+3)^2*ell^2*
         (4*Real.rpow 2 ((B+1)*ell*au alpha))=
         (4*(B+3)^2*
          Real.rpow 2 ((B+1)*ell*au alpha))*ell^2:=by
           ring
       _<=(4*(B+3)^2*
          Real.rpow 2 ((B+1)*ell*au alpha))*ell^3:=
         mul_le_mul_of_nonneg_left hepow (by positivity)
       _=4*(B+3)^2*ell^3*
          Real.rpow 2 ((B+1)*ell*au alpha):=by
           ring
 constructor
 ·exact Set.toFinite _
 constructor
 ·simpa [ell,alpha] using hcount
 ·have hquantApply:=hquant Z D
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hZ)) hD
  have hmul:=mul_le_mul_of_nonneg_right hcount (by positivity:(0:ℝ)<=ell)
  calc
   ((aR D Z B).ncard:ℝ)*
     Nat.ceil (Real.logb 2 (4*D))=
     ((aR D Z B).ncard:ℝ)*ell:=by rfl
   _<=(CB*(ell:ℝ)^3*
     Real.rpow 2 ((B+1)*ell*au alpha))*ell:=hmul
   _=CB*(ell:ℝ)^4*
     Real.rpow 2 ((B+1)*ell*au alpha):=by ring
   _<=Real.sqrt D:=by simpa [ell,alpha] using hquantApply
theorem nO (B:ℝ) (hB:2< B) (D:ℕ) (hD:0< D)
  (w:al)
  (hspan:B*Nat.ceil (Real.logb 2 (4*D))<=w.span):
  Set.Subsingleton
   {μ:ℚ | D<=μ.den/\μ.den< 2*D/\
    e6 w μ∈Set.Ioo (0:ℝ) 1}:=by
 intro μ hμ ν hν
 by_contra hne
 let ell:=Nat.ceil (Real.logb 2 (4*(D:ℝ)))
 have hell_eq:ell=Nat.clog 2 (4*D):=by
  dsimp [ell]
  simpa only [Nat.cast_ofNat,Nat.cast_mul] using
   Real.natCeil_logb_natCast 2 (4*D)
 have hfourD:4*D<=2^ell:=by
  rw [hell_eq]
  exact Nat.le_pow_clog (by omega) _
 have hellpos:0< ell:=by
  rw [hell_eq,Nat.lt_clog_iff_pow_lt (by omega)]
  simp
  omega
 have htwoellR:(2*ell:ℝ)< (w.span:ℝ):=by
  have hmul:(2:ℝ)*ell< B*ell:=
   mul_lt_mul_of_pos_right hB (by exact_mod_cast hellpos)
  have hspan':B*(ell:ℝ)<=(w.span:ℝ):=by
   simpa [ell] using hspan
  nlinarith
 have htwoell:2*ell< w.span:=by exact_mod_cast htwoellR
 have hbandpow:(4*D)^2<=2^(2*ell):=by
  calc
   (4*D)^2<=(2^ell)^2:=Nat.pow_le_pow_left hfourD 2
   _=2^(2*ell):=by
    rw [←pow_mul]
    congr 1
    omega
 have hpowlt:2^(2*ell)< 2^w.span:=by
  exact Nat.pow_lt_pow_right (by omega) htwoell
 have hdenpowNat:4*D^2< 2^w.span:=by
  have hD1:1<=D:=hD
  calc
   4*D^2<=(4*D)^2:=by nlinarith
   _<=2^(2*ell):=hbandpow
   _< 2^w.span:=hpowlt
 have hdenpow:(4:ℝ)*(D:ℝ)^2< (2:ℝ)^w.span:=by
  exact_mod_cast hdenpowNat
 have hdenpos:(0:ℝ)< 4*(D:ℝ)^2:=by positivity
 have hrecip:1/(2:ℝ)^w.span< 1/(4*(D:ℝ)^2):=
  one_div_lt_one_div_of_lt hdenpos hdenpow
 have hμcyl:=lA w (μ:ℝ) hμ.2.2
 have hνcyl:=lA w (ν:ℝ) hν.2.2
 have hpowpos:(0:ℝ)< (2:ℝ)^w.span:=by positivity
 have hwidth:
   (((c1 w:ℝ)+1)/(2:ℝ)^w.span)-
     ((c1 w:ℝ)/(2:ℝ)^w.span)=
    1/(2:ℝ)^w.span:=by
  field_simp
  ring
 have habs:|(μ:ℝ)-(ν:ℝ)|< 1/(2:ℝ)^w.span:=by
  rw [abs_lt]
  constructor<;> linarith [hμcyl.1,hμcyl.2,hνcyl.1,hνcyl.2,hwidth]
 have hfracne:(μ.num:ℚ)/μ.den≠(ν.num:ℚ)/ν.den:=by
  intro heq
  apply hne
  rw [←μ.num_div_den,←ν.num_div_den]
  exact heq
 have hfarey:=oo μ.num ν.num μ.den ν.den D
  (Rat.den_pos μ) (Rat.den_pos ν) hμ.2.1 hν.2.1 hfracne
 have hcastdiff:
   ((μ.num:ℝ)/μ.den-(ν.num:ℝ)/ν.den)=
    (μ:ℝ)-(ν:ℝ):=by
  simp only [Rat.cast_def]
 rw [hcastdiff] at hfarey
 linarith
theorem dL (μ:ℚ):
  ao μ=.interior↔μ∈Set.Ioo (0:ℚ) 1:=by
 simp only [ao,Set.mem_Ioo]
 split_ifs with h0 h1 hi
 ·simp_all
 ·simp_all
 ·simp_all
 ·simp_all
theorem al.gy
  (w:al) (bound:ℕ):
  ∀ r< (w.bQ bound).length,
   (w.bQ bound).dX r<=bound:=by
 induction w generalizing bound with
 | nil=> simp [bQ]
 | cons g gs ih=>
   simp only [bQ]
   by_cases hbg:bound< g
   ·rw [if_pos hbg]
    intro r hr
    have hr0:r=0:=by simp at hr;omega
    subst r
    simp [al.dX]
   ·rw [if_neg hbg]
    intro r hr
    have hgle:g<=bound:=Nat.le_of_not_gt hbg
    cases r with
    | zero=> simp [al.dX]
    | succ r=>
      have hrTail:r< (bQ gs (bound-g)).length:=by
       simpa using hr
      have hrec:=ih (bound-g) r hrTail
      simp only [al.dX,List.take_succ_cons,List.sum_cons]
      simp only [al.dX] at hrec
      omega
theorem aO.tail (Q g:ℕ) (line:ac)
  (gs:al) (h:aO Q line (g::gs)):
  aO Q (line.ay Q g) gs:=by
 intro r hr
 obtain ⟨state,dC,cp⟩:=h (r+1) (by simpa using hr)
 have hstate:=(aP Q line _ _).mp dC
 refine ⟨(line.ay Q g).ah Q (gs.take r),
  (aP Q (line.ay Q g) _ _).mpr rfl,?_⟩
 have hstate':state=
   (line.ay Q g).ah Q (gs.take r):=by
  simpa [ac.ah] using hstate
 rw [←hstate']
 exact cp
theorem lL (Q:ℕ) (hQ:0< Q)
  (u v:ac) (w z:al)
  (hslope:u.aL Q=v.aL Q)
  (hwpos:w.cb) (hzpos:z.cb)
  (hw:aO Q u w)
  (hz:aO Q v z):
  w.IsPrefix z\/z.IsPrefix w:=by
 induction w generalizing u v z with
 | nil=> exact Or.inl List.nil_prefix
 | cons g gs ih=>
   cases z with
   | nil=> exact Or.inr List.nil_prefix
   | cons h hs=>
     have hg:1<=g:=hwpos g (by simp)
     have hh:1<=h:=hzpos h (by simp)
     obtain ⟨u0,hu0traj,hu0int⟩:=hw 0 (by simp)
     obtain ⟨ug,hugtraj,hugint⟩:=hw 1 (by simp)
     obtain ⟨vh,hvhtraj,hvhint⟩:=hz 1 (by simp)
     have hu0:u0=u:=
      (aP Q u [] u0).mp hu0traj
     subst u0
     have hug:ug=u.ay Q g:=by
      simpa [ac.ah] using
       (aP Q u [g] ug).mp hugtraj
     have hvh:vh=v.ay Q h:=by
      simpa [ac.ah] using
       (aP Q v [h] vh).mp hvhtraj
     subst ug
     subst vh
     have hμ:(u.aL Q:ℝ)∈Set.Ioo (0:ℝ) 1:=by
      have hμq:u.aL Q∈Set.Ioo (0:ℚ) 1:=
       (dL _).mp hu0int
      exact ⟨by exact_mod_cast hμq.1,by exact_mod_cast hμq.2⟩
     have hgmem:g∈{d:ℕ | 1<=d/\
       (2:ℝ)^d*(u.aL Q:ℝ)-1∈Set.Ioo (0:ℝ) 1}:=by
      refine ⟨hg,?_⟩
      have hnextq:(u.ay Q g).aL Q∈Set.Ioo (0:ℚ) 1:=
       (dL _).mp hugint
      have hnext:((u.ay Q g).aL Q:ℝ)∈
        Set.Ioo (0:ℝ) 1:=
       ⟨by exact_mod_cast hnextq.1,by exact_mod_cast hnextq.2⟩
      rw [ac.bE Q hQ] at hnext
      exact_mod_cast hnext
     have hhmem:h∈{d:ℕ | 1<=d/\
       (2:ℝ)^d*(u.aL Q:ℝ)-1∈Set.Ioo (0:ℝ) 1}:=by
      refine ⟨hh,?_⟩
      have hnextq:(v.ay Q h).aL Q∈Set.Ioo (0:ℚ) 1:=
       (dL _).mp hvhint
      have hnext:((v.ay Q h).aL Q:ℝ)∈
        Set.Ioo (0:ℝ) 1:=
       ⟨by exact_mod_cast hnextq.1,by exact_mod_cast hnextq.2⟩
      rw [ac.bE Q hQ] at hnext
      rw [←hslope] at hnext
      exact_mod_cast hnext
     have hgh:g=h:=(lB (u.aL Q:ℝ) hμ) hgmem hhmem
     subst h
     have hslope':(u.ay Q g).aL Q=
       (v.ay Q g).aL Q:=by
      rw [ac.bE Q hQ,
       ac.bE Q hQ,hslope]
     have c9:=ih (u.ay Q g) (v.ay Q g) hs hslope'
      (by
       intro x hx
       exact hwpos x (by simp [hx]))
      (by
       intro x hx
       exact hzpos x (by simp [hx]))
      (aO.tail Q g u gs hw)
      (aO.tail Q g v hs hz)
     rcases c9 with hpre | hpre
     ·rcases hpre with ⟨tail,c9⟩
      refine Or.inl ⟨tail,?_⟩
      simpa using congrArg (List.cons g) c9
     ·rcases hpre with ⟨tail,c9⟩
      refine Or.inr ⟨tail,?_⟩
      simpa using congrArg (List.cons g) c9
theorem lR (Q bound:ℕ) (hQ:0< Q)
  (u v:ac) (w z:al)
  (hslope:u.aL Q=v.aL Q)
  (hwpos:w.cb) (hzpos:z.cb)
  (hw:aO Q u w)
  (hz:aO Q v z)
  (hwcross:bound< w.span) (hzcross:bound< z.span)
  (hwminimal:∀ r< w.length,w.dX r<=bound)
  (hzminimal:∀ r< z.length,z.dX r<=bound):
  w=z:=by
 rcases lL Q hQ u v w z hslope hwpos hzpos hw hz with
  hwz | hzw
 ·by_contra hne
  have hlen:w.length< z.length:=
   lt_of_le_of_ne hwz.length_le (fun heq=>
    hne (hwz.eq_of_length heq))
  have htake:z.take w.length=w:=(List.prefix_iff_eq_take.mp hwz).symm
  have hmin:=hzminimal w.length hlen
  rw [al.dX,htake] at hmin
  exact (Nat.not_lt_of_ge hmin) hwcross
 ·by_contra hne
  have hlen:z.length< w.length:=
   lt_of_le_of_ne hzw.length_le (fun heq=>
    hne (hzw.eq_of_length heq).symm)
  have htake:w.take z.length=z:=(List.prefix_iff_eq_take.mp hzw).symm
  have hmin:=hwminimal z.length hlen
  rw [al.dX,htake] at hmin
  exact (Nat.not_lt_of_ge hmin) hzcross
theorem h7
  (Q:ℕ) (hQ:0< Q) (u v:ac)
  (hu:Int.gcd u.H u.K=1) (hv:Int.gcd v.H v.K=1)
  (hslope:u.aL Q=v.aL Q):
  u.H=v.H/\u.K=v.K:=by
 have hHnat:u.H.natAbs=v.H.natAbs:=by
  rw [dj Q hQ u hu,
   dj Q hQ v hv,hslope]
 have huH:(u.H.natAbs:ℤ)=u.H:=
  Int.natAbs_of_nonneg u.gD.le
 have hvH:(v.H.natAbs:ℤ)=v.H:=
  Int.natAbs_of_nonneg v.gD.le
 have hH:u.H=v.H:=by
  calc
   u.H=(u.H.natAbs:ℤ):=huH.symm
   _=(v.H.natAbs:ℤ):=congrArg (fun n:ℕ=> (n:ℤ)) hHnat
   _=v.H:=hvH
 refine ⟨hH,?_⟩
 have hQ0:(Q:ℚ)≠0:=by exact_mod_cast hQ.ne'
 have hH0:(u.H:ℚ)≠0:=by exact_mod_cast (ne_of_gt u.gD)
 rw [ac.aL,ac.aL,←hH] at hslope
 field_simp [hQ0,hH0] at hslope
 exact_mod_cast hslope
theorem i3
  (Q bR:ℕ) (hQ:0< Q) (B b4:ℝ) (hB:2< B)
  (W:aa) (Z0:ℕ) (aw:aW)
  (σ:bM)
  (k₁ k₂:ℕ) (data₁ data₂:aN)
  (block₁ block₂:aM)
  (hrec₁:ex Q bR B b4 W Z0 aw σ
   k₁ data₁ block₁ (ax Q data₁ block₁).aq)
  (hrec₂:ex Q bR B b4 W Z0 aw σ
   k₂ data₂ block₂ (ax Q data₂ block₂).aq):
  (ax Q data₁ block₁).H=
    (ax Q data₂ block₂).H/\
   (ax Q data₁ block₁).K=
    (ax Q data₂ block₂).K/\
   cc W bR data₁ block₁=
    cc W bR data₂ block₂:=by
 rcases hrec₁ with
  ⟨hselected₁,hvalid₁,hfrequent₁,hblock₁,hoccurs₁,
   hoffset₁,hcandidate₁,hD₁,hencoding₁,hprimitive₁,
   hline₁,hstep₁,hrealizes₁,hgeometric₁,hblockTrajectory₁,
   hlower₁,hupper₁,hpositive₁,hinterior₁⟩
 rcases hrec₂ with
  ⟨hselected₂,hvalid₂,hfrequent₂,hblock₂,hoccurs₂,
   hoffset₂,hcandidate₂,hD₂,hencoding₂,hprimitive₂,
   hline₂,hstep₂,hrealizes₂,hgeometric₂,hblockTrajectory₂,
   hlower₂,hupper₂,hpositive₂,hinterior₂⟩
 have hlong:B*Nat.ceil (Real.logb 2 (4*σ.D))<=σ.bz.span:=by
  rw [←hcandidate₁.1.2.2.1]
  exact hcandidate₁.2.2.2.1
 have hgeometric₁':=hgeometric₁
 have hgeometric₂':=hgeometric₂
 unfold fq at hgeometric₁' hgeometric₂'
 rw [(ax Q data₁ block₁).cA Q hQ]
  at hgeometric₁'
 rw [(ax Q data₂ block₂).cA Q hQ]
  at hgeometric₂'
 have hslope:(ax Q data₁ block₁).aL Q=
   (ax Q data₂ block₂).aL Q:=
  (nO B hB σ.D hD₁ σ.bz hlong)
   hgeometric₁' hgeometric₂'
 obtain ⟨hH,hK⟩:=h7
  Q hQ (ax Q data₁ block₁) (ax Q data₂ block₂)
  hprimitive₁ hprimitive₂ hslope
 refine ⟨hH,hK,?_⟩
 have hblockGaps₁:block₁.bz=σ.bz:=
  congrArg bM.bz hencoding₁
 have hblockGaps₂:block₂.bz=σ.bz:=
  congrArg bM.bz hencoding₂
 have hendSlope:
   (aQ Q data₁ block₁).aL Q=
    (aQ Q data₂ block₂).aL Q:=by
  unfold aQ
  rw [hblockGaps₁,hblockGaps₂]
  exact ac.cC Q hQ _ _ _ hslope
 let bound:=2*W.L+bR
 apply lR Q bound hQ
  (aQ Q data₁ block₁)
  (aQ Q data₂ block₂)
  (cc W bR data₁ block₁)
  (cc W bR data₂ block₂)
  hendSlope hpositive₁ hpositive₂ hinterior₁ hinterior₂
  hlower₁ hlower₂
 ·intro r hr
  exact al.gy
   (b5 data₁ block₁) bound r hr
 ·intro r hr
  exact al.gy
   (b5 data₂ block₂) bound r hr
theorem g1 {S:Set ℕ}
  (e:bB S) (i n:ℕ) (aU:al)
  (dd:aU.IsPrefix (aA e i n)):
  aU=aA e i aU.length:=by
 have hlen:aU.length<=n:=by
  have:=dd.length_le
  simpa [aA] using this
 have hcanonical:
   (aA e i aU.length).IsPrefix
    (aA e i n):=by
  rw [show n=aU.length+(n-aU.length) by omega,
   ep]
  exact List.prefix_append _ _
 have hwordTake:=List.prefix_iff_eq_take.mp dd
 have hcanonicalTake:=List.prefix_iff_eq_take.mp hcanonical
 have hcanonicalLength:
   (aA e i aU.length).length=aU.length:=by
  simp [aA]
 calc
  aU=(aA e i n).take aU.length:=hwordTake
  _=(aA e i n).take
    (aA e i aU.length).length:=by
   rw [hcanonicalLength]
  _=aA e i aU.length:=hcanonicalTake.symm
theorem k8 {S:Set ℕ}
  (e:bB S) (i n bK:ℕ) (hoffset:bK<=n):
  (aA e i n).drop bK=
   aA e (i+bK) (n-bK):=by
 rw [show n=bK+(n-bK) by omega,
  ep]
 simp [aA]
theorem h5
  (Q X x:ℕ) (R:bq) (hden:R.eta.den=Q)
  (line:ac)
  (hcontains:line.dm (x:ℤ) (bF R x))
  (hx:x<=3*X) (hX:1<=X)
  (cp:ao (line.aL Q)=.interior):
  |(line.aH:ℝ)|<=
   8*(Q:ℝ)*(line.H:ℝ)*X:=by
 have hQ:0< Q:=by
  rw [←hden]
  exact Rat.den_pos R.eta
 have hμ:=(dL _).mp cp
 have hQr:(0:ℚ)< Q:=by exact_mod_cast hQ
 have hHr:(0:ℚ)< line.H:=by exact_mod_cast line.gD
 have hdenQ:(0:ℚ)< (Q:ℚ)*(line.H:ℚ):=
  mul_pos hQr hHr
 have hKq:(0:ℚ)< line.K:=by
  rw [ac.aL] at hμ
  exact (div_pos_iff_of_pos_right hdenQ).mp hμ.1
 have hKltq:(line.K:ℚ)< (Q:ℚ)*line.H:=by
  rw [ac.aL] at hμ
  exact (div_lt_one hdenQ).mp hμ.2
 have hKnonneg:(0:ℝ)<=line.K:=by
  exact_mod_cast hKq.le
 have hKupper:(line.K:ℝ)<=(Q:ℝ)*line.H:=by
  exact_mod_cast hKltq.le
 have hcarryNonneg:(0:ℝ)<=bF R x:=by
  exact_mod_cast (ia R).2.1 x
 have hcarryUpper:(bF R x:ℝ)<=(Q:ℝ)*(x+2):=by
  have hi:=(ia R).2.2.1 x
  rw [hden] at hi
  exact_mod_cast hi
 rcases hcontains with ⟨t,hcoord,hcarry⟩
 have hbInt:line.aH=
   line.H*bF R x-line.K*(x:ℤ):=by
  unfold ac.aH
  rw [hcoord,hcarry]
  ring
 have hbReal:(line.aH:ℝ)=
   (line.H:ℝ)*bF R x-(line.K:ℝ)*x:=by
  exact_mod_cast hbInt
 rw [hbReal]
 have hHnonneg:(0:ℝ)<=line.H:=by exact_mod_cast line.gD.le
 have hxnonneg:(0:ℝ)<=x:=by positivity
 have hQnonneg:(0:ℝ)<=Q:=by positivity
 have hXreal:(1:ℝ)<=X:=by exact_mod_cast hX
 have hxreal:(x:ℝ)<=3*X:=by exact_mod_cast hx
 have habs:|(line.H:ℝ)*bF R x-(line.K:ℝ)*x|<=
   (line.H:ℝ)*bF R x+(line.K:ℝ)*x:=by
  simpa [abs_of_nonneg (mul_nonneg hHnonneg hcarryNonneg),
   abs_of_nonneg (mul_nonneg hKnonneg hxnonneg)] using
    abs_sub_le ((line.H:ℝ)*bF R x) 0 ((line.K:ℝ)*x)
 calc
  |(line.H:ℝ)*bF R x-(line.K:ℝ)*x|<=
    (line.H:ℝ)*bF R x+(line.K:ℝ)*x:=habs
  _<=(line.H:ℝ)*((Q:ℝ)*(x+2))+
    ((Q:ℝ)*line.H)*x:=by gcongr
  _<=8*(Q:ℝ)*(line.H:ℝ)*X:=by
   nlinarith [mul_nonneg hQnonneg hHnonneg,
    mul_nonneg (mul_nonneg hQnonneg hHnonneg)
     (zero_le_one.trans hXreal)]
theorem go
  (Q:ℕ) (W:aa) (Z0 k:ℕ)
  (data:aN) (cu:data.Valid Q W Z0 k)
  (block:aM) (hoccurs:aM.gU data.am block)
  (aU:al) (dd:aU.IsPrefix (b5 data block)):
  block.bz++aU=aA W.ag
   (k-W.s+(ak W k).length+data.aJ.length+
    block.bK)
   (block.bz.length+aU.length):=by
 let start:=k-W.s+(ak W k).length+data.aJ.length
 have cm:=data.fZ Q W Z0 k cu
 have hoffset:block.bK<=data.am.bz.length:=
  le_trans (Nat.le_add_right block.bK block.bz.length) hoccurs.1
 have hdrop:data.am.bz.drop block.bK=
   aA W.ag (start+block.bK)
    (data.am.bz.length-block.bK):=by
  let n:=data.am.bz.length
  calc
   data.am.bz.drop block.bK=
     (aA W.ag
      (k-W.s+(ak W k).length+data.aJ.length)
      n).drop block.bK:=by rw [cm]
   _=aA W.ag
     (k-W.s+(ak W k).length+data.aJ.length+
      block.bK) (n-block.bK):=
    k8 W.ag _ n block.bK hoffset
   _=aA W.ag (start+block.bK)
     (data.am.bz.length-block.bK):=by rfl
 have hsplit:data.am.bz.drop block.bK=
   block.bz++data.am.bz.drop (block.bK+block.bz.length):=by
  calc
   data.am.bz.drop block.bK=
     (data.am.bz.drop block.bK).take block.bz.length++
      (data.am.bz.drop block.bK).drop block.bz.length:=
    (List.take_append_drop _ _).symm
   _=block.bz++
     data.am.bz.drop (block.bK+block.bz.length):=by
    rw [hoccurs.2,List.drop_drop]
 have hprefix:(block.bz++aU).IsPrefix
   (data.am.bz.drop block.bK):=by
  rcases dd with ⟨tail,c9⟩
  refine ⟨tail,?_⟩
  rw [hsplit]
  simp only [List.append_assoc]
  rw [c9]
  rfl
 rw [hdrop] at hprefix
 simpa [start,Nat.add_assoc] using
  g1 W.ag
   (start+block.bK) (data.am.bz.length-block.bK)
   (block.bz++aU) hprefix
theorem gm
  (Q:ℕ) (W:aa) (Z0 k:ℕ)
  (hden:W.ar.eta.den=Q)
  (data:aN) (cu:data.Valid Q W Z0 k)
  (block:aM) (hoccurs:aM.gU data.am block)
  (t:ℤ) (hparameter:dQ Q W k data block t)
  (aU:al) (dd:aU.IsPrefix (b5 data block)):
  ((aQ Q data block).ah Q aU).dm
   (W.ag.a
    (k-W.s+(ak W k).length+data.aJ.length+
     block.bK+block.bz.length+aU.length))
   (bF W.ar (W.ag.a
    (k-W.s+(ak W k).length+data.aJ.length+
     block.bK+block.bz.length+aU.length))):=by
 let i:=k-W.s+(ak W k).length+data.aJ.length+
  block.bK
 have hstart:(ax Q data block).dm
   (W.ag.a i) (bF W.ar (W.ag.a i)):=by
  rcases hparameter with ⟨hx,hr,ht⟩
  have hi:k-W.s+bV W k data block=i:=by
   unfold bV
   dsimp [i]
   omega
  change (W.ag.a (k-W.s+bV W k data block):ℤ)=
    (ax Q data block).A+(ax Q data block).H*t at hx
  change bF W.ar
    (W.ag.a (k-W.s+bV W k data block))=
     (ax Q data block).C+(ax Q data block).K*t at hr
  refine ⟨t,?_,?_⟩
  ·rw [←hi]
   exact hx
  ·rw [←hi]
   exact hr
 have hwordEnum:=go
  Q W Z0 k data cu block hoccurs aU dd
 have hpoint:=(ax Q data block).e2
  Q W.ar hden W.ag i (block.bz.length+aU.length) hstart
 rw [←hwordEnum,ac.cO] at hpoint
 simpa [i,aQ,Nat.add_assoc] using hpoint
theorem hU
  (Q:ℕ) (W:aa) (Z0 k:ℕ)
  (data:aN) (cu:data.Valid Q W Z0 k)
  (block:aM) (hoccurs:aM.gU data.am block)
  (aU:al) (dd:aU.IsPrefix (b5 data block)):
  k-W.s+(ak W k).length+data.aJ.length+
    block.bK+block.bz.length+aU.length<=k+1:=by
 have hwordLen:aU.length<=(b5 data block).length:=
  dd.length_le
 have hblockEnd:block.bK+block.bz.length<=
   data.am.bz.length:=hoccurs.1
 have hsourceSuffixLen:(b5 data block).length=
   data.am.bz.length-(block.bK+block.bz.length):=by
  simp [b5]
 rw [hsourceSuffixLen] at hwordLen
 obtain ⟨fj,hactual⟩:=cu.2.2.2.2.2.1
 have hbeforeSegment:data.aJ.length+data.am.bz.length<=
   (aE W k).length:=by
  rw [hactual]
  simp
 have hinitialPrefix:(ak W k).IsPrefix
   (W.aI k):=al.bX _ _
 have hpLen:(ak W k).length<=
   (W.aI k).length:=hinitialPrefix.length_le
 have hactualLen:(aE W k).length=
   (W.aI k).length-(ak W k).length:=by
  simp [aE]
 have hrawLen:(W.aI k).length<=W.m:=
  ed W k
 rw [hactualLen] at hbeforeSegment
 have hsk:W.s<=k:=cu.1
 rw [aa.m] at hrawLen
 omega
theorem fM
  (Q bR:ℕ) (W:aa) (Z0 k:ℕ)
  (data:aN) (cu:data.Valid Q W Z0 k)
  (block:aM) (hoccurs:aM.gU data.am block)
  (aU:al) (dd:aU.IsPrefix (b5 data block))
  (hgap:a8 W.ag k<=W.L+bR+1)
  (hscale:W.L+bR+1<=W.X):
  W.ag.a
    (k-W.s+(ak W k).length+data.aJ.length+
     block.bK+block.bz.length+aU.length)<=3*W.X:=by
 classical
 let j:=k-W.s+(ak W k).length+data.aJ.length+
  block.bK+block.bz.length+aU.length
 have hj:j<=k+1:=by
  exact hU Q W Z0 k data cu block hoccurs
   aU dd
 have hmono:W.ag.a j<=W.ag.a (k+1):=
  W.ag.b8.monotone hj
 have hkAnchor:k∈W.bH:=by
  have hhigh:=cu.2.1
  rw [bv,Finset.mem_filter] at hhigh
  exact hhigh.1
 have hkUpper:W.ag.a k<=2*W.X:=
  (Finset.mem_filter.mp hkAnchor).2.2
 have hnext:W.ag.a (k+1)=
   W.ag.a k+a8 W.ag k:=by
  simp only [a8]
  exact (Nat.add_sub_of_le
   (W.ag.b8 (Nat.lt_succ_self k)).le).symm
 dsimp [j] at hmono
 rw [hnext] at hmono
 omega
theorem ac.iq
  (Q:ℕ) (u v:ac) (aU:al)
  (hH:u.H=v.H) (hK:u.K=v.K):
  (u.ah Q aU).H=(v.ah Q aU).H/\
   (u.ah Q aU).K=(v.ah Q aU).K:=by
 induction aU generalizing u v with
 | nil=> exact ⟨hH,hK⟩
 | cons g gs ih=>
   simp only [ac.ah]
   apply ih
   ·simpa [ac.ay] using hH
   ·simp only [ac.ay]
    rw [hH,hK]
theorem aO.nL
  (Q:ℕ) (line:ac) (aU:al)
  (h:aO Q line aU):
  ao (line.aL Q)=.interior:=by
 obtain ⟨state,dC,cp⟩:=h 0 (by simp)
 have hstate:=(aP Q line [] state).mp
  dC
 rw [hstate] at cp
 simpa [ac.ah] using cp
theorem aO.n9
  (Q:ℕ) (line:ac) (aU:al)
  (h:aO Q line aU):
  ao ((line.ah Q aU).aL Q)=.interior:=by
 obtain ⟨state,dC,cp⟩:=h aU.length (by simp)
 have hstate:=(aP Q line
  (aU.take aU.length) state).mp dC
 rw [hstate] at cp
 simpa using cp
theorem jM
  (W:aa) (k:ℕ) (hsk:W.s<=k):
  a8 W.ag k∈W.aI k:=by
 rw [aa.aI,dif_pos hsk]
 simp only [aa.ly,d8,List.mem_map,List.mem_range]
 refine ⟨W.s,?_,?_⟩
 ·simp
 ·congr 1
  omega
theorem m2 (L:ℕ) (hL:1<=L):
  2*L<=2^L:=by
 induction L with
 | zero=> omega
 | succ L ih=>
   by_cases hL0:L=0
   ·subst L
    norm_num
   ·have hLpos:1<=L:=by omega
    have hrec:=ih hLpos
    rw [pow_succ]
    nlinarith
theorem jn (ad:br)
  (F:db) (hF:F.cW ad):
  Tendsto (fun L:ℕ=> aD (F.aG L)) atTop atTop:=by
 have hXtop:Tendsto (fun L:ℕ=> ((F.aG L).X:ℝ)) atTop atTop:=by
  simpa [aa.X,F.du,a4] using
   (tendsto_pow_atTop_atTop_of_one_lt (r:=(2:ℝ)) (by norm_num))
 have hexponent:0< (1:ℝ)/2+ad.af.rho:=by
  linarith [ad.af.mi]
 have hpow:=(tendsto_rpow_atTop hexponent).comp hXtop
 apply hpow.congr'
 filter_upwards [] with L
 unfold aD
 rw [F.d9 L,hF.2.1]
 rfl
theorem kd (bR:ℕ) (F:db):
  ∀ᶠ L:ℕ in atTop,
   (F.aG L).L+bR+1<=(F.aG L).X:=by
 filter_upwards [eventually_ge_atTop (max 1 (bR+1))] with L hL
 have hLone:1<=L:=(le_max_left _ _).trans hL
 have hLC:bR+1<=L:=(le_max_right _ _).trans hL
 rw [F.du,aa.X,F.du,a4]
 have htwo:=m2 L hLone
 omega
theorem fh
  (Q bR:ℕ) (B b4:ℝ) (W:aa) (Z0 k:ℕ)
  (aw:aW) (σ:bM)
  (data:aN) (block:aM)
  (hden:W.ar.eta.den=Q)
  (hgap:∀ j:ℕ,j∈W.bH->
   ∀ g∈W.aI j,g<=W.L+bR+1)
  (hscale:W.L+bR+1<=W.X)
  (hrec:ex Q bR B b4 W Z0 aw σ
   k data block (ax Q data block).aq)
  (t:ℤ) (hparameter:dQ Q W k data block t):
  |((aQ Q data block).aH:ℝ)|<=
    8*(Q:ℝ)*((aQ Q data block).H:ℝ)*W.X/\
   |(((aQ Q data block).ah Q
     (cc W bR data block)).aH:ℝ)|<=
    8*(Q:ℝ)*
     (((aQ Q data block).ah Q
      (cc W bR data block)).H:ℝ)*W.X:=by
 classical
 rcases hrec with
  ⟨_hselected,cu,_hfrequent,_hblock,hoccurs,_hoffset,
   _hcandidate,_hD,_hencoding,_hprimitive,_hline,_hstep,
   _hrealizes,_hgeometric,_hblockTrajectory,_hlower,_hupper,
   _hpositive,cp⟩
 let aU:=cc W bR data block
 have dd:aU.IsPrefix (b5 data block):=by
  exact al.bX _ _
 have hkAnchor:k∈W.bH:=by
  have hhigh:=cu.2.1
  rw [bv,Finset.mem_filter] at hhigh
  exact hhigh.1
 have hgapAt:a8 W.ag k<=W.L+bR+1:=
  hgap k hkAnchor _ (jM W k cu.1)
 have hXone:1<=W.X:=by
  rw [aa.X,a4]
  exact Left.one_le_pow_of_le (by norm_num:(1:ℕ)<=2) W.L
 have hendContains:=gm Q W Z0 k hden
  data cu block hoccurs t hparameter [] List.nil_prefix
 have hendCoord:=fM Q bR W Z0 k
  data cu block hoccurs [] List.nil_prefix hgapAt hscale
 have hfinalContains:=gm Q W Z0 k hden
  data cu block hoccurs t hparameter aU dd
 have hfinalCoord:=fM Q bR W Z0 k
  data cu block hoccurs aU dd hgapAt hscale
 have hstartInterior:=aO.nL Q
  (aQ Q data block) aU cp
 have hendInterior:=aO.n9 Q
  (aQ Q data block) aU cp
 constructor
 ·simpa [aU,ac.ah] using
   h5 Q W.X
    (W.ag.a
     (k-W.s+(ak W k).length+data.aJ.length+
      block.bK+block.bz.length+[].length))
    W.ar hden (aQ Q data block)
    (by simpa [ac.ah] using hendContains)
    hendCoord hXone hstartInterior
 ·exact h5 Q W.X
   (W.ag.a
    (k-W.s+(ak W k).length+data.aJ.length+
     block.bK+block.bz.length+aU.length))
   W.ar hden
   ((aQ Q data block).ah Q aU)
   hfinalContains hfinalCoord hXone hendInterior
theorem j7
  (Q X:ℕ) (b4 frequency:ℝ) (u v:ac) (aU:al)
  (hQ:0< Q) (hCstep:0< b4) (hX:0< X)
  (hfrequency:16*(Q:ℝ)*b4< frequency)
  (hH:u.H=v.H) (hK:u.K=v.K)
  (hstep:(u.H:ℝ)<=b4*X/frequency)
  (hspan:(X:ℝ)^2< (2:ℝ)^aU.span)
  (huBound:|((u.ah Q aU).aH:ℝ)|<=
   8*(Q:ℝ)*(u.H:ℝ)*X)
  (hvBound:|((v.ah Q aU).aH:ℝ)|<=
   8*(Q:ℝ)*(u.H:ℝ)*X):
  u.aH=v.aH:=by
 by_contra hne
 let δ:ℤ:=u.aH-v.aH
 have hδne:δ≠0:=sub_ne_zero.mpr hne
 have hδabsInt:(1:ℤ)<=|δ|:=by
  exact Int.add_one_le_iff.mpr (abs_pos.mpr hδne)
 have hδabs:(1:ℝ)<=|(δ:ℝ)|:=by
  exact_mod_cast hδabsInt
 have hmonoInt:=ac.f1
  Q u v aU hH hK
 have hmonoReal:
   ((u.ah Q aU).aH:ℝ)-
     ((v.ah Q aU).aH:ℝ)=
    (2:ℝ)^aU.span*(δ:ℝ):=by
  exact_mod_cast hmonoInt
 have hpowPos:(0:ℝ)< (2:ℝ)^aU.span:=by positivity
 have hpowLeDiff:(2:ℝ)^aU.span<=
   |((u.ah Q aU).aH:ℝ)-
    ((v.ah Q aU).aH:ℝ)|:=by
  rw [hmonoReal,abs_mul,abs_of_pos hpowPos]
  nlinarith
 have hdiffUpper:
   |((u.ah Q aU).aH:ℝ)-
     ((v.ah Q aU).aH:ℝ)|<=
    16*(Q:ℝ)*(u.H:ℝ)*X:=by
  calc
   |((u.ah Q aU).aH:ℝ)-
     ((v.ah Q aU).aH:ℝ)|<=
     |((u.ah Q aU).aH:ℝ)|+
      |((v.ah Q aU).aH:ℝ)|:=
    abs_sub _ _
   _<=16*(Q:ℝ)*(u.H:ℝ)*X:=by
    nlinarith
 have hfrequencyPos:0< frequency:=by
  have hQC:0< 16*(Q:ℝ)*b4:=by positivity
  linarith
 have hHfrequency:(u.H:ℝ)*frequency<=b4*X:=by
  exact (le_div_iff₀ hfrequencyPos).mp hstep
 have hQreal:(0:ℝ)< Q:=by exact_mod_cast hQ
 have hXreal:(0:ℝ)< X:=by exact_mod_cast hX
 have hHreal:(0:ℝ)< u.H:=by exact_mod_cast u.gD
 have hpowUpper:(2:ℝ)^aU.span<=
   16*(Q:ℝ)*(u.H:ℝ)*X:=
  hpowLeDiff.trans hdiffUpper
 have hmulUpper:(2:ℝ)^aU.span*frequency<=
   (16*(Q:ℝ)*b4)*(X:ℝ)^2:=by
  calc
   (2:ℝ)^aU.span*frequency<=
     (16*(Q:ℝ)*(u.H:ℝ)*X)*frequency:=by
    exact mul_le_mul_of_nonneg_right hpowUpper hfrequencyPos.le
   _=(16*(Q:ℝ)*X)*((u.H:ℝ)*frequency):=by ring
   _<=(16*(Q:ℝ)*X)*(b4*X):=by
    exact mul_le_mul_of_nonneg_left hHfrequency (by positivity)
   _=(16*(Q:ℝ)*b4)*(X:ℝ)^2:=by ring
 have hconstantPos:0< 16*(Q:ℝ)*b4:=by positivity
 have hpowRealPos:0< (2:ℝ)^aU.span:=by positivity
 have hmulLower₁:
   (X:ℝ)^2*(16*(Q:ℝ)*b4)<
    (2:ℝ)^aU.span*(16*(Q:ℝ)*b4):=
  mul_lt_mul_of_pos_right hspan hconstantPos
 have hmulLower₂:
   (2:ℝ)^aU.span*(16*(Q:ℝ)*b4)<
    (2:ℝ)^aU.span*frequency:=
  mul_lt_mul_of_pos_left hfrequency hpowRealPos
 have hmulLower:
   (16*(Q:ℝ)*b4)*(X:ℝ)^2<
    (2:ℝ)^aU.span*frequency:=by
  rw [mul_comm (16*(Q:ℝ)*b4) ((X:ℝ)^2)]
  exact hmulLower₁.trans hmulLower₂
 linarith
theorem m9 (bR:ℕ) (W:aa)
  (aU:al) (hspan:2*W.L+bR< aU.span):
  (W.X:ℝ)^2< (2:ℝ)^aU.span:=by
 have hexponent:2*W.L< aU.span:=by omega
 have hnat:2^(2*W.L)< 2^aU.span:=
  Nat.pow_lt_pow_right (by omega) hexponent
 have hreal:(2:ℝ)^(2*W.L)< (2:ℝ)^aU.span:=by
  exact_mod_cast hnat
 rw [aa.X,a4,Nat.cast_pow,Nat.cast_ofNat]
 convert hreal using 1
 ring
theorem ac.fd
  (u v:ac) (hu:Int.gcd u.H u.K=1)
  (hv:Int.gcd v.H v.K=1) (hH:u.H=v.H) (hK:u.K=v.K)
  (hb:u.aH=v.aH):
  u.aq=v.aq:=by
 unfold ac.aq ac.a3
  ac.co ac.bu
 simp only [hu,hv]
 congr 1
 ·simpa using congrArg Int.natAbs hH
 ·simpa using hK
 ·simpa using hb
theorem nH (ad:br)
  (gap:dF ad.Q) (b4:ℝ) (hCstep:0< b4):
  ∃ Zmin:ℕ,
   ∀ Z0:ℕ,Zmin<=Z0->
    ∀ F:db,F.cW ad->
     ∀ᶠ L:ℕ in atTop,
      ∀ aw:aW,
       cB ad.Q (F.aG L) Z0 aw->
        ∀ σ:bM,
         σ∈aR σ.D σ.Z ad.af.B->
          0< σ.D->
           Set.Subsingleton
            (g9 ad.Q gap.bR
             ad.af.B b4 (F.aG L) Z0
             aw σ):=by
 classical
 refine ⟨0,?_⟩
 intro Z0 _hZ0 F hF
 have hfrequencyTop:=jn ad F hF
 have hfrequencyEventually:∀ᶠ L:ℕ in atTop,
   16*(ad.Q:ℝ)*b4< aD (F.aG L):=by
  filter_upwards [tendsto_atTop.1 hfrequencyTop
   (16*(ad.Q:ℝ)*b4+1)] with L hL
  linarith
 filter_upwards [cR ad gap F hF,
  kd gap.bR F,
  hfrequencyEventually] with L hgapL hscaleL hfrequencyL
 intro aw _hselection σ _hσ _hD
 rintro line₁ ⟨k₁,data₁,block₁,hsource₁,hselected₁,hline₁⟩
  line₂ ⟨k₂,data₂,block₂,hsource₂,hselected₂,hline₂⟩
 change ca ad.Q gap.bR ad.af.B
  b4 (F.aG L) Z0 aw σ (k₁,block₁) at hsource₁
 change ca ad.Q gap.bR ad.af.B
  b4 (F.aG L) Z0 aw σ (k₂,block₂) at hsource₂
 rcases hsource₁ with ⟨data₁',t₁,hrec₁',hparameter₁'⟩
 rcases hsource₂ with ⟨data₂',t₂,hrec₂',hparameter₂'⟩
 have hdata₁:data₁'=data₁:=by
  apply Option.some.inj
  exact hrec₁'.1.symm.trans hselected₁
 have hdata₂:data₂'=data₂:=by
  apply Option.some.inj
  exact hrec₂'.1.symm.trans hselected₂
 subst data₁'
 subst data₂'
 have hrec₁:=hrec₁'
 have hrec₂:=hrec₂'
 have hparameter₁:=hparameter₁'
 have hparameter₂:=hparameter₂'
 obtain ⟨hrawH,hrawK,dd⟩:=i3
  ad.Q gap.bR ad.kH ad.af.B b4
   ad.af.ot (F.aG L) Z0 aw σ
   k₁ k₂ data₁ data₂ block₁ block₂ hrec₁ hrec₂
 have hden:(F.aG L).ar.eta.den=ad.Q:=by
  rw [F.g6]
  exact hF.1
 have hgapW:∀ j:ℕ,j∈(F.aG L).bH->
   ∀ g∈(F.aG L).aI j,
    g<=(F.aG L).L+gap.bR+1:=by
  intro j hj g hg
  rw [F.du]
  exact hgapL j hj g hg
 have hbounds₁:=fh
  ad.Q gap.bR ad.af.B b4 (F.aG L) Z0 k₁
   aw σ data₁ block₁ hden hgapW hscaleL hrec₁ t₁ hparameter₁
 have hbounds₂:=fh
  ad.Q gap.bR ad.af.B b4 (F.aG L) Z0 k₂
   aw σ data₂ block₂ hden hgapW hscaleL hrec₂ t₂ hparameter₂
 rcases hrec₁' with
  ⟨_hselectedRec₁,_hvalid₁,_hfrequent₁,_hblock₁,_hoccurs₁,
   _hoffset₁,_hcandidate₁,_hD₁,hencoding₁,hprimitive₁,
   _hlineRec₁,hstep₁,_hrealizes₁,_hgeometric₁,
   _hblockTrajectory₁,hlower₁,_hupper₁,_hpositive₁,_hinterior₁⟩
 rcases hrec₂' with
  ⟨_hselectedRec₂,_hvalid₂,_hfrequent₂,_hblock₂,_hoccurs₂,
   _hoffset₂,_hcandidate₂,_hD₂,hencoding₂,hprimitive₂,
   _hlineRec₂,_hstep₂,_hrealizes₂,_hgeometric₂,
   _hblockTrajectory₂,_hlower₂,_hupper₂,_hpositive₂,_hinterior₂⟩
 have hblockGaps₁:block₁.bz=σ.bz:=
  congrArg bM.bz hencoding₁
 have hblockGaps₂:block₂.bz=σ.bz:=
  congrArg bM.bz hencoding₂
 have hendH:(aQ ad.Q data₁ block₁).H=
   (aQ ad.Q data₂ block₂).H:=by
  unfold aQ
  rw [hblockGaps₁,hblockGaps₂]
  exact (ac.iq ad.Q
   (ax ad.Q data₁ block₁)
   (ax ad.Q data₂ block₂) σ.bz hrawH hrawK).1
 have hendK:(aQ ad.Q data₁ block₁).K=
   (aQ ad.Q data₂ block₂).K:=by
  unfold aQ
  rw [hblockGaps₁,hblockGaps₂]
  exact (ac.iq ad.Q
   (ax ad.Q data₁ block₁)
   (ax ad.Q data₂ block₂) σ.bz hrawH hrawK).2
 have hcanonHInt:
   ((ax ad.Q data₁ block₁).aq.H:ℤ)=
    (ax ad.Q data₁ block₁).H:=by
  rw [(ax ad.Q data₁ block₁).c5]
  simp [ac.a3,ac.bu,
   hprimitive₁]
 have hcanonHReal:
   ((ax ad.Q data₁ block₁).aq.H:ℝ)=
    ((ax ad.Q data₁ block₁).H:ℝ):=by
  exact_mod_cast hcanonHInt
 have hrawStep:((ax ad.Q data₁ block₁).H:ℝ)<=
   b4*(F.aG L).X/aD (F.aG L):=by
  rw [←hcanonHReal]
  exact hstep₁
 have hendRawH:(aQ ad.Q data₁ block₁).H=
   (ax ad.Q data₁ block₁).H:=by
  exact ac.gh ad.Q _ _
 have hendStep:((aQ ad.Q data₁ block₁).H:ℝ)<=
   b4*(F.aG L).X/aD (F.aG L):=by
  rw [hendRawH]
  exact hrawStep
 have huBound:
   |(((aQ ad.Q data₁ block₁).ah ad.Q
     (cc (F.aG L) gap.bR data₁ block₁)).aH:ℝ)|<=
    8*(ad.Q:ℝ)*
     ((aQ ad.Q data₁ block₁).H:ℝ)*
      (F.aG L).X:=by
  simpa only [ac.gh] using hbounds₁.2
 have hvBound:
   |(((aQ ad.Q data₂ block₂).ah ad.Q
     (cc (F.aG L) gap.bR data₁ block₁)).aH:ℝ)|<=
    8*(ad.Q:ℝ)*
     ((aQ ad.Q data₁ block₁).H:ℝ)*
      (F.aG L).X:=by
  rw [dd,hendH]
  simpa only [ac.gh] using hbounds₂.2
 have hspanPower:((F.aG L).X:ℝ)^2<
   (2:ℝ)^(cc (F.aG L) gap.bR data₁ block₁).span:=
  m9 gap.bR (F.aG L)
   (cc (F.aG L) gap.bR data₁ block₁) hlower₁
 have hXpos:0< (F.aG L).X:=by
  rw [aa.X,a4]
  positivity
 have hendIntercept:
   (aQ ad.Q data₁ block₁).aH=
    (aQ ad.Q data₂ block₂).aH:=by
  apply j7 ad.Q (F.aG L).X
   b4 (aD (F.aG L))
   (aQ ad.Q data₁ block₁)
   (aQ ad.Q data₂ block₂)
   (cc (F.aG L) gap.bR data₁ block₁)
   ad.kH hCstep hXpos hfrequencyL hendH hendK hendStep
   hspanPower huBound hvBound
 have hblockMono:
   (aQ ad.Q data₁ block₁).aH-
     (aQ ad.Q data₂ block₂).aH=
    (2:ℤ)^σ.bz.span*
     ((ax ad.Q data₁ block₁).aH-
      (ax ad.Q data₂ block₂).aH):=by
  unfold aQ
  rw [hblockGaps₁,hblockGaps₂]
  exact ac.f1 ad.Q
   (ax ad.Q data₁ block₁)
   (ax ad.Q data₂ block₂) σ.bz hrawH hrawK
 have hrawIntercept:
   (ax ad.Q data₁ block₁).aH=
    (ax ad.Q data₂ block₂).aH:=by
  have hproduct:(2:ℤ)^σ.bz.span*
    ((ax ad.Q data₁ block₁).aH-
     (ax ad.Q data₂ block₂).aH)=0:=by
   rw [←hblockMono,hendIntercept]
   simp
  have hpowNe:(2:ℤ)^σ.bz.span≠0:=pow_ne_zero _ (by norm_num)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hproduct).resolve_left hpowNe)
 have hcanonical:
   (ax ad.Q data₁ block₁).aq=
    (ax ad.Q data₂ block₂).aq:=
  ac.fd
   _ _ hprimitive₁ hprimitive₂ hrawH hrawK hrawIntercept
 calc
  line₁=(ax ad.Q data₁ block₁).aq:=hline₁.symm
  _=(ax ad.Q data₂ block₂).aq:=hcanonical
  _=line₂:=hline₂
theorem nr (ad:br)
  (gap:dF ad.Q) (b4:ℝ) (hCstep:0< b4):
  ∃ Zmin:ℕ,
   ∀ Z0:ℕ,Zmin<=Z0->
    ∀ F:db,F.cW ad->
     ∀ᶠ L:ℕ in atTop,
      ∀ aw:aW,
       cB ad.Q (F.aG L) Z0 aw->
        ∀ σ:bM,
         σ∈aR σ.D σ.Z ad.af.B->
          0< σ.D->
           (cx ad.Q gap.bR
             ad.af.B b4 (F.aG L) Z0
             aw σ).Finite/\
            ((cx ad.Q gap.bR
              ad.af.B b4 (F.aG L) Z0
              aw σ).ncard:ℝ)<=
             (ad.Q:ℝ)*(b4+4)*
              (F.aG L).m*(F.aG L).X/σ.D:=by
 classical
 obtain ⟨Zmin,hline⟩:=nH ad gap b4 hCstep
 refine ⟨Zmin,?_⟩
 intro Z0 hZ0 F hF
 filter_upwards [hline Z0 hZ0 F hF] with L hlineL
 intro aw hselection σ hσ hD
 let W:=F.aG L
 let S:=cx ad.Q gap.bR ad.af.B
  b4 W Z0 aw σ
 have hsubsingleton:=hlineL aw hselection σ hσ hD
 by_cases hSne:S.Nonempty
 ·rcases hSne with ⟨⟨k₀,block₀⟩,hsource₀⟩
  have hsource₀':=hsource₀
  change ca ad.Q gap.bR
   ad.af.B b4 W Z0 aw σ (k₀,block₀) at hsource₀'
  rcases hsource₀' with ⟨data₀,t₀,hrec₀,hparameter₀⟩
  rcases hrec₀ with
   ⟨hselected₀,hvalid₀,hfrequent₀,hblock₀,hoccurs₀,
    hoffset₀,hcandidate₀,hD₀,hencoding₀,hprimitive₀,
    hline₀,hstep₀,hrealizes₀,hgeometric₀,hblockTrajectory₀,
    hlower₀,hupper₀,hpositive₀,hinterior₀⟩
  let base:=ax ad.Q data₀ block₀
  have hbaseMem:base.aq∈
    g9 ad.Q gap.bR ad.af.B
     b4 W Z0 aw σ:=by
   exact ⟨k₀,data₀,block₀,hsource₀,hselected₀,rfl⟩
  let P:Set ℤ:=eg W.X base
  let J:Set ℕ:=Set.Iio W.m
  let parameterCode:ℤ × ℕ->Option (ℕ × ℕ):=fun tj=>
   some ((base.A+base.H*tj.1).toNat,tj.2)
  let envelope:Set (Option (ℕ × ℕ)):=parameterCode '' (P ×ˢ J)
  have hPfinite:P.Finite:=by
   exact (gG ad.Q W.X ad.kH base
    hprimitive₀).2.1
  have hPJfinite:(P ×ˢ J).Finite:=
   hPfinite.prod (Set.finite_Iio W.m)
  have henvelopeFinite:envelope.Finite:=hPJfinite.image parameterCode
  have himageSubset:eB W aw '' S⊆envelope:=by
   rintro _ ⟨⟨k,block⟩,hsource,rfl⟩
   have hsource':=hsource
   change ca ad.Q gap.bR
    ad.af.B b4 W Z0 aw σ (k,block) at hsource'
   rcases hsource' with ⟨data,tsource,hrec,hparameter⟩
   rcases hrec with
    ⟨cn,cu,hfrequent,hblock,hoccurs,
     hoffset,hcandidate,hDsource,hencoding,ch,
     hline,hstep,hrealizes,hgeometric,hblockTrajectory,
     hlower,hupper,hpositive,cp⟩
   have hlineMem:(ax ad.Q data block).aq∈
     g9 ad.Q gap.bR ad.af.B
      b4 W Z0 aw σ:=
    ⟨k,data,block,hsource,cn,rfl⟩
   have hlineEq:base.aq=
     (ax ad.Q data block).aq:=
    hsubsingleton hbaseMem hlineMem
   have hxOwn:=jr ad.Q W k data block
    tsource hparameter
   have hxBase:base.aq.dm
     (cQ W k data block:ℤ)
     (bF W.ar (cQ W k data block)):=by
    rw [hlineEq]
    exact hxOwn
   obtain ⟨t,hxt,hrt⟩:=
    base.es hprimitive₀
     (cQ W k data block:ℤ)
     (bF W.ar (cQ W k data block)) hxBase
   have hsourceCorridor:=
    iK ad.Q W k data block
     tsource hparameter
   have hxsource:=hparameter.1
   change-(W.X:ℤ)<=
     (ax ad.Q data block).A+
       (ax ad.Q data block).H*tsource/\
    (ax ad.Q data block).A+
       (ax ad.Q data block).H*tsource<=
      3*W.X at hsourceCorridor
   rw [←hxsource] at hsourceCorridor
   have htP:t∈P:=by
    change-(W.X:ℤ)<=base.A+base.H*t/\
     base.A+base.H*t<=3*W.X
    rw [←hxt]
    exact hsourceCorridor
   have htJ:bV W k data block∈J:=hoffset
   refine ⟨(t,bV W k data block),⟨htP,htJ⟩,?_⟩
   have htoNat:(base.A+base.H*t).toNat=
     cQ W k data block:=by
    rw [←hxt]
    simp
   rw [spatialSourceCode_of_selected W aw k block data cn]
   simp [parameterCode,htoNat]
  have hcodeImageFinite:(eB W aw '' S).Finite:=
   henvelopeFinite.subset himageSubset
  have hinjective:=kU ad.Q gap.bR
   ad.af.B b4 W Z0 aw σ
  have hSfinite:S.Finite:=
   Set.Finite.of_finite_image hcodeImageFinite hinjective
  refine ⟨hSfinite,?_⟩
  have hcardImage:S.ncard=
    (eB W aw '' S).ncard:=
   hinjective.ncard_image.symm
  have hcardSubset:
    (eB W aw '' S).ncard<=envelope.ncard:=
   Set.ncard_le_ncard himageSubset henvelopeFinite
  have hcardEnvelope:envelope.ncard<=(P ×ˢ J).ncard:=by
   exact Set.ncard_image_le hPJfinite
  have hcardNat:S.ncard<=P.ncard*W.m:=by
   rw [hcardImage]
   calc
    (eB W aw '' S).ncard<=envelope.ncard:=hcardSubset
    _<=(P ×ˢ J).ncard:=hcardEnvelope
    _=P.ncard*J.ncard:=Set.ncard_prod
    _=P.ncard*W.m:=by rw [Set.ncard_Iio_nat]
  have hcardReal:(S.ncard:ℝ)<=(P.ncard:ℝ)*W.m:=by
   exact_mod_cast hcardNat
  have hPbound:=(gG ad.Q W.X ad.kH base
   hprimitive₀).2.2
  have hdenBand:σ.D<=(base.aL ad.Q).den:=hrealizes₀.1
  have hHden:=(gG ad.Q W.X ad.kH base
   hprimitive₀).1
  have hgcdLe:Nat.gcd (base.aL ad.Q).den ad.Q<=ad.Q:=
   Nat.gcd_le_right _ ad.kH
  have hgcdDvd:Nat.gcd (base.aL ad.Q).den ad.Q ∣
    (base.aL ad.Q).den:=Nat.gcd_dvd_left _ _
  have hdenStepNat:(base.aL ad.Q).den<=
    base.H.natAbs*ad.Q:=by
   calc
    (base.aL ad.Q).den=
      (base.aL ad.Q).den/
        Nat.gcd (base.aL ad.Q).den ad.Q*
       Nat.gcd (base.aL ad.Q).den ad.Q:=
     (Nat.div_mul_cancel hgcdDvd).symm
    _<=(base.aL ad.Q).den/
        Nat.gcd (base.aL ad.Q).den ad.Q*ad.Q:=
     Nat.mul_le_mul_left _ hgcdLe
    _=base.H.natAbs*ad.Q:=by rw [hHden]
  have hprimitiveBase:Int.gcd base.H base.K=1:=hprimitive₀
  have hcanonHInt:(base.aq.H:ℤ)=base.H:=by
   rw [base.c5]
   simp only [ac.a3,
    ac.bu,hprimitiveBase]
   norm_num
  have hcanonHReal:(base.aq.H:ℝ)=(base.H:ℝ):=by
   exact_mod_cast hcanonHInt
  have hXone:(1:ℝ)<=W.X:=by
   rw [aa.X,a4]
   exact_mod_cast Nat.one_le_two_pow
  have hfrequencyOne:(1:ℝ)<=aD W:=by
   unfold aD
   exact Real.one_le_rpow hXone (by
    have:=W.af.mi
    linarith)
  have hfrequencyPos:(0:ℝ)< aD W:=
   lt_of_lt_of_le zero_lt_one hfrequencyOne
  have hstepBase:(base.H:ℝ)<=b4*W.X:=by
   rw [←hcanonHReal]
   refine hstep₀.trans ?_
   rw [div_le_iff₀ hfrequencyPos]
   have hnonneg:0<=b4*(W.X:ℝ):=by positivity
   nlinarith
  have hHnatReal:(base.H.natAbs:ℝ)=(base.H:ℝ):=by
   have hHnatInt:(base.H.natAbs:ℤ)=base.H:=
    Int.natAbs_of_nonneg base.gD.le
   calc
    (base.H.natAbs:ℝ)=((base.H.natAbs:ℤ):ℝ):=by norm_num
    _=(base.H:ℝ):=by rw [hHnatInt]
  have hdenStepReal:((base.aL ad.Q).den:ℝ)<=
    (ad.Q:ℝ)*b4*W.X:=by
   have hcast:((base.aL ad.Q).den:ℝ)<=
     (base.H.natAbs:ℝ)*ad.Q:=by exact_mod_cast hdenStepNat
   rw [hHnatReal] at hcast
   nlinarith [show (0:ℝ)<=ad.Q by positivity]
  have hDStep:(σ.D:ℝ)<=(ad.Q:ℝ)*b4*W.X:=by
   have hDden:(σ.D:ℝ)<=((base.aL ad.Q).den:ℝ):=by
    exact_mod_cast hdenBand
   exact hDden.trans hdenStepReal
  have hDreal:(0:ℝ)< σ.D:=by exact_mod_cast hD
  have hDdenReal:(σ.D:ℝ)<=(base.aL ad.Q).den:=by
   exact_mod_cast hdenBand
  have hfourFraction:
    4*(ad.Q:ℝ)*W.X/(base.aL ad.Q).den<=
     4*(ad.Q:ℝ)*W.X/σ.D:=by
   exact div_le_div_of_nonneg_left (by positivity) hDreal hDdenReal
  have honeFraction:(1:ℝ)<=
    (ad.Q:ℝ)*b4*W.X/σ.D:=by
   rw [le_div_iff₀ hDreal]
   simpa [one_mul] using hDStep
  have hPfinal:(P.ncard:ℝ)<=
    (ad.Q:ℝ)*(b4+4)*W.X/σ.D:=by
   calc
    (P.ncard:ℝ)<=1+
      4*(ad.Q:ℝ)*W.X/
       (base.aL ad.Q).den:=hPbound
    _<=(ad.Q:ℝ)*b4*W.X/σ.D+
      4*(ad.Q:ℝ)*W.X/σ.D:=
     add_le_add honeFraction hfourFraction
    _=(ad.Q:ℝ)*(b4+4)*W.X/σ.D:=by ring
  have hmnonneg:(0:ℝ)<=W.m:=by positivity
  calc
   (S.ncard:ℝ)<=(P.ncard:ℝ)*W.m:=hcardReal
   _<=((ad.Q:ℝ)*(b4+4)*W.X/σ.D)*W.m:=
    mul_le_mul_of_nonneg_right hPfinal hmnonneg
   _=(ad.Q:ℝ)*(b4+4)*W.m*W.X/σ.D:=by ring
 ·have hSempty:S=∅:=Set.not_nonempty_iff_eq_empty.mp hSne
  have hemptyResult:S.Finite/\
    (S.ncard:ℝ)<=(ad.Q:ℝ)*(b4+4)*
     W.m*W.X/σ.D:=by
   rw [hSempty]
   constructor
   ·exact Set.finite_empty
   ·simp only [Set.ncard_empty,CharP.cast_eq_zero]
    positivity
  simpa [S,W] using hemptyResult
def dI (n:ℕ):ℕ:=2^Nat.log 2 n
@[simp] theorem dyadicFloorBand_pos (n:ℕ):0< dI n:=by
 simp [dI]
theorem fY (n:ℕ):
  ∃ k:ℕ,dI n=2^k:=by
 exact ⟨Nat.log 2 n,rfl⟩
theorem jj {n:ℕ} (hn:0< n):
  dI n<=n:=by
 exact Nat.pow_log_le_self 2 hn.ne'
theorem eV (n:ℕ):
  n< 2*dI n:=by
 simpa [dI,pow_succ,Nat.mul_comm] using
  (Nat.lt_pow_succ_log_self (by omega:1< 2) n)
def gE (span count:ℕ):ℕ:=
 dI (span/count)
theorem lc {span count:ℕ}
  (hcount:0< count) (hcountSpan:count<=span):
  0< gE span count/\
   gE span count*count<=span/\
   span< 2*gE span count*count:=by
 have hquotPos:0< span/count:=Nat.div_pos hcountSpan hcount
 have hlower:=jj hquotPos
 have hupper:=eV (span/count)
 refine ⟨dyadicFloorBand_pos _,?_,?_⟩
 ·exact (Nat.le_div_iff_mul_le hcount).mp hlower
 ·exact (Nat.div_lt_iff_lt_mul hcount).mp hupper
theorem lK
  {span count m Z Z0:ℕ} {y:ℝ}
  (hm:0< m) (hcount:count<=m)
  (hy:(m:ℝ)*Z0< y) (hspan:y/16<=span)
  (hmeanUpper:span< 2*Z*count):
  (Z0:ℝ)/32< Z:=by
 have hcountReal:(count:ℝ)<=m:=by exact_mod_cast hcount
 have hspanReal:(span:ℝ)< 2*Z*count:=by exact_mod_cast hmeanUpper
 have hcoef:(0:ℝ)<=2*Z:=by positivity
 have hcountScaled:(2:ℝ)*Z*count<=2*Z*m:=
  mul_le_mul_of_nonneg_left hcountReal hcoef
 have hmReal:(0:ℝ)< m:=by positivity
 nlinarith
theorem mA
  {span count q D Z:ℕ} {cspan:ℝ}
  (hcspan:0< cspan)
  (hZavg:(Z:ℝ)<=(span:ℝ)/count)
  (hden:cspan*Real.rpow 2 ((span:ℝ)/count)<=q)
  (hqband:q< 2*D):
  cspan/2*(2:ℝ)^Z<=D:=by
 have hrpow:Real.rpow 2 (Z:ℝ)<=
   Real.rpow 2 ((span:ℝ)/count):=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) hZavg
 have hpow:(2:ℝ)^Z<=
   Real.rpow 2 ((span:ℝ)/count):=by
  simpa [Real.rpow_natCast] using hrpow
 have hscaled:=mul_le_mul_of_nonneg_left hpow hcspan.le
 have hqbandReal:(q:ℝ)< 2*D:=by exact_mod_cast hqband
 nlinarith
theorem av.mL
  (Q D:ℕ) (hQ:0< Q)
  (am:av) (cm:am.Valid Q)
  (hqband:am.q< 2*D):
  ∀ g∈am.bz,
   g<=Nat.ceil (Real.logb 2 (4*D)):=by
 intro g hg
 rcases cm with
  ⟨_hQ,_hpositive,_hprimitive,htrace,_hq_one,_hq_odd,hslopes⟩
 obtain ⟨r,hr,hget⟩:=List.getElem_of_mem hg
 have hμmemTrace:
   (am.bD.ah Q (am.bz.take r)).aL Q∈
    av.e5 Q am.bD am.bz:=by
  unfold av.e5
  apply List.mem_map_of_mem
  exact List.mem_range.mpr (by omega)
 have hνmemTrace:
   (am.bD.ah Q (am.bz.take (r+1))).aL Q∈
    av.e5 Q am.bD am.bz:=by
  unfold av.e5
  apply List.mem_map_of_mem
  exact List.mem_range.mpr (by omega)
 have hμmem:
   (am.bD.ah Q (am.bz.take r)).aL Q∈
    am.mY:=by
  rw [htrace]
  exact hμmemTrace
 have hνmem:
   (am.bD.ah Q (am.bz.take (r+1))).aL Q∈
    am.mY:=by
  rw [htrace]
  exact hνmemTrace
 let μ:=(am.bD.ah Q (am.bz.take r)).aL Q
 let ν:=
  (am.bD.ah Q (am.bz.take (r+1))).aL Q
 have hμdata:=hslopes μ (by simpa [μ] using hμmem)
 have hνdata:=hslopes ν (by simpa [ν] using hνmem)
 have htake:am.bz.take (r+1)=
   am.bz.take r++[g]:=by
  rw [←hget]
  simpa only [List.concat_eq_append] using (List.take_concat_get hr).symm
 have hνμ:ν=(2:ℚ)^g*μ-1:=by
  calc
   ν=(am.bD.ah Q
     (am.bz.take r++[g])).aL Q:=by rw [←htake]
   _=((am.bD.ah Q (am.bz.take r)).ah
     Q [g]).aL Q:=by rw [ac.cO]
   _=((am.bD.ah Q
     (am.bz.take r)).ay Q g).aL Q:=rfl
   _=(2:ℚ)^g*μ-1:=by
    rw [ac.bE Q hQ]
 have hμlower:(1:ℚ)/am.q<=μ:=by
  have hdenpos:(0:ℚ)< μ.den:=by positivity
  have hnumone:(1:ℚ)<=μ.num:=by
   exact_mod_cast (show (1:ℤ)<=μ.num by
    exact (Int.add_one_le_iff).2 (Rat.num_pos.mpr hμdata.1.1))
  calc
   (1:ℚ)/am.q=1/μ.den:=by rw [hμdata.2.1]
   _<=(μ.num:ℚ)/μ.den:=
    (div_le_div_iff_of_pos_right hdenpos).2 hnumone
   _=μ:=Rat.num_div_den μ
 have hpowμ:(2:ℚ)^g*μ< 2:=by
  rw [hνμ] at hνdata
  linarith [hνdata.1.2]
 have hqpos:(0:ℚ)< am.q:=by positivity
 have hpowdiv:(2:ℚ)^g/am.q< 2:=by
  calc
   (2:ℚ)^g/am.q=(2:ℚ)^g*(1/am.q):=by ring
   _<=(2:ℚ)^g*μ:=
    mul_le_mul_of_nonneg_left hμlower (by positivity)
   _< 2:=hpowμ
 have hpowltRat:(2:ℚ)^g< 2*am.q:=
  (div_lt_iff₀ hqpos).1 hpowdiv
 have hpowlt:2^g< 4*D:=by
  have hpowltNat:2^g< 2*am.q:=by exact_mod_cast hpowltRat
  omega
 have hellEq:Nat.ceil (Real.logb 2 (4*D))=Nat.clog 2 (4*D):=by
  simpa only [Nat.cast_ofNat,Nat.cast_mul] using
   Real.natCeil_logb_natCast 2 (4*D)
 rw [hellEq]
 exact ((Nat.lt_clog_iff_pow_lt (by omega)).2 hpowlt).le
theorem kc
  (Q:ℕ) (W:aa) (Z0 k:ℕ)
  (hden:W.ar.eta.den=Q)
  (data:aN) (cu:data.Valid Q W Z0 k)
  (block:aM) (hoccurs:aM.gU data.am block)
  (hoffset:bV W k data block< W.m):
  ∃ t:ℤ,dQ Q W k data block t:=by
 classical
 let i:=k-W.s+(ak W k).length+data.aJ.length
 have hstart:=data.kA Q W Z0 k hden cu
 rcases hstart with ⟨t,hx,hr⟩
 have cm:=data.fZ Q W Z0 k cu
 have hoffsetSegment:block.bK<=data.am.bz.length:=
  le_trans (Nat.le_add_right block.bK block.bz.length) hoccurs.1
 have htakePrefix:(data.am.bz.take block.bK).IsPrefix
   (aA W.ag i data.am.bz.length):=by
  rw [←cm]
  exact List.take_prefix _ _
 have htakeLen:(data.am.bz.take block.bK).length=block.bK:=by
  simp [hoffsetSegment]
 have htake:data.am.bz.take block.bK=
   aA W.ag i block.bK:=by
  have:=g1 W.ag i
   data.am.bz.length (data.am.bz.take block.bK) htakePrefix
  simpa [htakeLen] using this
 have hpoint:=data.am.bD.dN
  Q W.ar hden W.ag i block.bK t hx hr
 rw [←htake] at hpoint
 have hindex:i+block.bK=
   k-W.s+bV W k data block:=by
  unfold bV
  dsimp [i]
  omega
 have hindexLe:k-W.s+bV W k data block<=k:=by
  rw [aa.m] at hoffset
  have hsk:W.s<=k:=cu.1
  omega
 have hkAnchor:k∈W.bH:=by
  have hhigh:=cu.2.1
  rw [bv,Finset.mem_filter] at hhigh
  exact hhigh.1
 have hxUpper:cQ W k data block<=2*W.X:=by
  unfold cQ
  calc
   W.ag.a (k-W.s+bV W k data block)<=
     W.ag.a k:=W.ag.b8.monotone hindexLe
   _<=2*W.X:=(Finset.mem_filter.mp hkAnchor).2.2
 refine ⟨t,?_,?_,?_⟩
 ·unfold cQ ax
  rw [←hindex]
  exact hpoint.1
 ·unfold cQ ax
  rw [←hindex]
  exact hpoint.2
 ·change-(W.X:ℤ)<=(ax Q data block).A+
    (ax Q data block).H*t/\
   (ax Q data block).A+
    (ax Q data block).H*t<=3*W.X
  have hxEq:(ax Q data block).A+
    (ax Q data block).H*t=
     (cQ W k data block:ℤ):=by
   symm
   unfold cQ ax
   rw [←hindex]
   exact hpoint.1
  rw [hxEq]
  constructor
  ·have hneg:-(W.X:ℤ)<=0:=neg_nonpos.mpr (by positivity)
   exact hneg.trans (by positivity)
  ·exact_mod_cast (hxUpper.trans (by omega:2*W.X<=3*W.X))
local instance affineLineCountableForStrict:Countable ac:=by
 let lW:ac->ℤ × ℤ × ℤ × ℤ:=fun line=>
  (line.A,line.C,line.H,line.K)
 exact (show Function.Injective lW from by
  intro line₁ line₂ h
  cases line₁
  cases line₂
  simp only [lW,Prod.mk.injEq] at h
  simp_all).countable
private theorem g4 {α β:Type*}
  [Countable α] [MeasurableSpace β] (f:β->ℝ) (hf:Measurable f)
  (P:α->Prop) (c:α->ℝ):
  MeasurableSet {x | ∃ a,P a/\f x<=c a}:=by
 classical
 rw [show {x | ∃ a,P a/\f x<=c a}=
   ⋃ a,if P a then {x | f x<=c a} else ∅ by
  ext x
  simp]
 exact MeasurableSet.iUnion fun a=> by
  by_cases ha:P a
  ·simpa [ha] using measurableSet_le hf measurable_const
  ·simp [ha]
private theorem f3
  (E:Set az)
  (hsection:∀ k:ℕ,MeasurableSet {T:ℝ | (k,T)∈E}):
  MeasurableSet E:=by
 rw [show E=⋃ k:ℕ,Set.prod {k} {T:ℝ | (k,T)∈E} by
  ext e
  rcases e with ⟨k,T⟩
  rw [Set.mem_iUnion]
  change (k,T)∈E↔
   ∃ i:ℕ,(k,T)∈Set.prod {i} {u:ℝ | (i,u)∈E}
  constructor
  ·intro h
   exact ⟨k,⟨by simp,h⟩⟩
  ·rintro ⟨i,hi⟩
   have hik:k=i:=hi.1
   subst i
   exact hi.2]
 exact MeasurableSet.iUnion fun k=>
  (MeasurableSet.singleton k).prod (hsection k)
theorem jQ (W:aa) (Z0:ℕ):
  MeasurableSet (W.dO Z0):=by
 exact W.fX.inter
  (measurableSet_lt
   (measurable_const:Measurable
    (fun _:az=> (W.m:ℝ)*Z0))
   W.e8)
private theorem gr
  (W:aa) (Z0 k:ℕ):
  MeasurableSet {T:ℝ | bC W Z0 (k,T)}:=by
 classical
 have hlargeSection:
   MeasurableSet {T:ℝ | (k,T)∈W.dO Z0}:=
  (jQ W Z0).preimage measurable_prodMk_left
 let P:ac × al->Prop:=fun lg=>
  cJ W Z0 (k,0) lg.1 lg.2/\
   aO W.ar.eta.den lg.1 lg.2
 have hexists:MeasurableSet
   {T:ℝ | ∃ lg:ac × al,
    P lg/\W.a2 (k,T)/8<=(lg.2.span:ℝ)}:=by
  apply g4
  exact W.e8.comp measurable_prodMk_left |>.div_const 8
 by_cases hfreq:cf W Z0 (ak W k)
 ·have heq:{T:ℝ | bC W Z0 (k,T)}=
    {T | (k,T)∈W.dO Z0/\
     ∃ lg:ac × al,
      P lg/\W.a2 (k,T)/8<=(lg.2.span:ℝ)}:=by
   ext T
   change
    ((k,T)∈W.dO Z0/\
     cf W Z0 (ak W k)/\
     ∃ line bz,
      cJ W Z0 (k,T) line bz/\
      aO W.ar.eta.den line bz/\
      W.a2 (k,T)/8<=(bz.span:ℝ))↔_
   have hactual:∀ line bz,
     cJ W Z0 (k,T) line bz↔
      cJ W Z0 (k,0) line bz:=by
    intro line bz
    rfl
   simp only [hfreq,true_and,hactual,P]
   constructor<;> aesop
  rw [heq]
  exact hlargeSection.inter hexists
 ·have heq:{T:ℝ | bC W Z0 (k,T)}=∅:=by
   ext T
   constructor
   ·intro h
    exact (hfreq h.2.1).elim
   ·intro h
    exact h.elim
  rw [heq]
  exact MeasurableSet.empty
theorem i5 (W:aa) (Z0:ℕ):
  MeasurableSet (a1 W Z0):=by
 apply f3
 intro k
 exact gr W Z0 k
theorem dn (W:aa) (Z0:ℕ):
  a1 W Z0⊆W.dB:=by
 intro e he
 exact he.1.1
def bP (aw:aW) (k:ℕ):ℕ:=
 match aw k with
 | none=> 1
 | some data=> dI data.am.q
def b6 (aw:aW) (k:ℕ):ℕ:=
 match aw k with
 | none=> 1
 | some data=> gE data.am.span data.am.cS
def bx (aw:aW) (k:ℕ):ℕ:=
 Nat.ceil (Real.logb 2 (4*bP aw k))
def cz (W:aa) (gap:dF W.ar.eta.den)
  (_k:ℕ):ℕ:=
 bw W gap.bR
def dp (W:aa)
  (aw:aW) (gap:dF W.ar.eta.den)
  (k:ℕ):List aM:=
 match aw k with
 | none=> []
 | some data=> dw data.am W.af.B
   (bx aw k) (b6 aw k)
   (cz W gap k)
@[simp] theorem selectedDenominatorBand_pos
  (aw:aW) (k:ℕ):
  0< bP aw k:=by
 simp only [bP]
 split<;> simp
@[simp] theorem selectedMeanGapBand_pos
  (aw:aW) (k:ℕ):
  0< b6 aw k:=by
 simp only [b6]
 split<;> simp [gE]
@[simp] theorem selectedLogLength_eq
  (aw:aW) (k:ℕ):
  bx aw k=
   Nat.ceil (Real.logb 2 (4*bP aw k)):=rfl
@[simp] theorem selectedForwardLength_eq
  (W:aa) (gap:dF W.ar.eta.den) (k:ℕ):
  cz W gap k=bw W gap.bR:=rfl
theorem eh
  (W:aa) (aw:aW)
  (gap:dF W.ar.eta.den) (k:ℕ)
  (data:aN) (cn:aw k=some data):
  dp W aw gap k=
   dw data.am W.af.B
    (bx aw k) (b6 aw k)
    (cz W gap k):=by
 simp [dp,cn]
theorem i2
  (Q:ℕ) (hQ:0< Q) (W:aa) (Z0:ℕ)
  (aw:aW)
  (gap:dF W.ar.eta.den) (e:az)
  (data:aN) (cn:aw e.1=some data)
  (cu:data.Valid Q W Z0 e.1)
  (hspan:W.a2 e/16<=data.am.span)
  (hcount:1<=data.am.cS)
  (hlarge:
   4*(cz W gap e.1+
    Nat.ceil ((W.af.B+1)*bx aw e.1))<=
     data.am.span):
  let blocks:=dp W aw gap e.1
  l0 data.am W.af.B
    (bx aw e.1)
    (b6 aw e.1)
    (cz W gap e.1) blocks/\
   blocks.Nodup/\
   (∀ block∈blocks,
    0<=aV (W.a2 e) blocks block)/\
   (∀ block∈blocks,
    aV (W.a2 e) blocks block<=
     32*Nat.ceil ((W.af.B+1)*
      bx aw e.1))/\
   (blocks.map (fun block=>
    aV (W.a2 e) blocks block)).sum=W.a2 e:=by
 let D:=bP aw e.1
 let Z:=b6 aw e.1
 let ell:=bx aw e.1
 let b0:=cz W gap e.1
 let blocks:=dp W aw gap e.1
 have cm:data.am.Valid Q:=cu.2.2.2.2.1
 have hqpos:0< data.am.q:=
  lt_trans (by omega) cm.2.2.2.2.1
 have hD:D=dI data.am.q:=by
  simp [D,bP,cn]
 have hDpos:0< D:=by simp [D]
 have hqband:data.am.q< 2*D:=by
  rw [hD]
  exact eV _
 have hcountPos:0< data.am.cS:=by omega
 have hcountSpan:data.am.cS<=data.am.span:=by
  rw [av.cS,av.span,
   al.span]
  exact List.length_le_sum_of_one_le data.am.bz fun g hg=>
   cm.2.1 g hg
 have hmean:Z*data.am.cS<=data.am.span/\
   data.am.span< 2*Z*data.am.cS:=by
  have hm:=lc hcountPos hcountSpan
  simpa [Z,b6,cn] using hm.2
 have hell:ell=Nat.ceil (Real.logb 2 (4*D)):=by
  simp [ell,D]
 have hellPos:0< ell:=by
  have hellEq:Nat.ceil (Real.logb 2 (4*D))=Nat.clog 2 (4*D):=by
   simpa only [Nat.cast_ofNat,Nat.cast_mul] using
    Real.natCeil_logb_natCast 2 (4*D)
  rw [hell,hellEq,Nat.lt_clog_iff_pow_lt (by omega)]
  simp
  omega
 have hgap:∀ g∈data.am.bz,g<=ell:=by
  rw [hell]
  exact data.am.mL Q D hQ cm hqband
 have hy0:0<=W.a2 e:=by
  unfold aa.a2
  positivity
 have hyUpper:W.a2 e<=16*data.am.span:=by
  nlinarith
 obtain ⟨result,hcover,hnodup,hnonneg,hbound,hsum⟩:=
  nq Q W.af.B W.af.ot data.am cm
   ell Z b0 hellPos (by simp [Z]) hgap hmean
   (by simpa [ell,b0] using hlarge) (W.a2 e) hy0 hyUpper
 have hdet:blocks=dw data.am W.af.B ell Z b0:=by
  simpa [blocks,ell,Z,b0] using
   eh W aw gap e.1 data cn
 have hresult:result=blocks:=hcover.1.trans hdet.symm
 subst result
 exact ⟨hcover,hnodup,hnonneg,hbound,hsum⟩
theorem av.lz
  (Q:ℕ) (am:av) (cm:am.Valid Q):
  (am.bD.aL Q).den=am.q:=by
 have hmem:am.bD.aL Q∈am.mY:=by
  rw [cm.2.2.2.1]
  unfold av.e5
  have hz:=List.mem_map_of_mem
   (f:=fun r=>
    (am.bD.ah Q (am.bz.take r)).aL Q)
   (a:=0) (List.mem_range.mpr (by simp:0< am.bz.length+1))
  simpa [ac.ah] using hz
 exact (cm.2.2.2.2.2.2 _ hmem).2.1
theorem j3
  (Q:ℕ) (hQ:0< Q) (line:ac)
  (ch:Int.gcd line.H line.K=1):
  (line.aL Q).den<=Q*line.H.natAbs:=by
 let q:=(line.aL Q).den
 let g:=Nat.gcd q Q
 have hformula:=dj Q hQ line ch
 have hgdvd:g ∣ q:=Nat.gcd_dvd_left q Q
 have hgQ:g<=Q:=Nat.gcd_le_right q hQ
 calc
  (line.aL Q).den=q:=rfl
  _=(q/g)*g:=(Nat.div_mul_cancel hgdvd).symm
  _=line.H.natAbs*g:=by rw [hformula]
  _<=line.H.natAbs*Q:=Nat.mul_le_mul_left _ hgQ
  _=Q*line.H.natAbs:=Nat.mul_comm _ _
theorem gZ
  (Q bR:ℕ) (hQ:0< Q) (b4:ℝ)
  (W:aa) (Z0 k:ℕ) (aw:aW)
  (data:aN) (cn:aw k=some data)
  (cu:data.Valid Q W Z0 k)
  (hstep:(data.am.bD.H:ℝ)<=
   b4*W.X/aD W)
  (hfrequency:4*(Q:ℝ)*b4<=aD W):
  bx aw k<=W.L+bR:=by
 let D:=bP aw k
 have cm:data.am.Valid Q:=cu.2.2.2.2.1
 have hqpos:0< data.am.q:=
  lt_trans (by omega) cm.2.2.2.2.1
 have hD:D=dI data.am.q:=by
  simp [D,bP,cn]
 have hDleq:D<=data.am.q:=by
  rw [hD]
  exact jj hqpos
 have ch:Int.gcd data.am.bD.H
   data.am.bD.K=1:=cm.2.2.1
 have hdenEq:=data.am.lz Q cm
 have hqHnat:data.am.q<=Q*data.am.bD.H.natAbs:=by
  rw [←hdenEq]
  exact j3 Q hQ data.am.bD ch
 have hHcast:(data.am.bD.H.natAbs:ℝ)=
   (data.am.bD.H:ℝ):=by
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos]
  exact_mod_cast data.am.bD.gD
 have hqH':(data.am.q:ℝ)<=
   ((Q*data.am.bD.H.natAbs:ℕ):ℝ):=by
  exact_mod_cast hqHnat
 have hqH:(data.am.q:ℝ)<=
   (Q:ℝ)*data.am.bD.H:=by
  simpa [hHcast] using hqH'
 have hfreqPos:0< aD W:=by
  unfold aD
  apply Real.rpow_pos_of_pos
  rw [aa.X,a4]
  positivity
 have hXnonneg:(0:ℝ)<=W.X:=by positivity
 have hscaledFrequency:
   4*(Q:ℝ)*b4*W.X<=W.X*aD W:=by
  nlinarith [mul_le_mul_of_nonneg_right hfrequency hXnonneg]
 have hratio:
   4*(Q:ℝ)*(b4*W.X/aD W)<=W.X:=by
  rw [show 4*(Q:ℝ)*(b4*W.X/aD W)=
   (4*Q*b4*W.X)/aD W by ring]
  exact (div_le_iff₀ hfreqPos).2 (by nlinarith)
 have hfourDReal:(4*D:ℕ)<=W.X:=by
  have hDqReal:(D:ℝ)<=data.am.q:=by exact_mod_cast hDleq
  have hchain:(4:ℝ)*D<=W.X:=by
   calc
    (4:ℝ)*D<=4*data.am.q:=
     mul_le_mul_of_nonneg_left hDqReal (by norm_num)
    _<=4*((Q:ℝ)*data.am.bD.H):=
     mul_le_mul_of_nonneg_left hqH (by norm_num)
    _<=4*(Q:ℝ)*(b4*W.X/aD W):=by
     nlinarith [mul_le_mul_of_nonneg_left hstep
      (show (0:ℝ)<=4*Q by positivity)]
    _<=W.X:=hratio
  exact_mod_cast hchain
 have hfourDpow:4*D<=2^(W.L+bR):=by
  calc
   4*D<=W.X:=hfourDReal
   _=2^W.L:=rfl
   _<=2^(W.L+bR):=Nat.pow_le_pow_right (by omega) (by omega)
 have hellEq:bx aw k=Nat.clog 2 (4*D):=by
  rw [bx]
  have hDdef:bP aw k=D:=rfl
  rw [hDdef]
  simpa only [Nat.cast_ofNat,Nat.cast_mul] using
   Real.natCeil_logb_natCast 2 (4*D)
 rw [hellEq,Nat.clog_le_iff_le_pow (by omega)]
 exact hfourDpow
theorem ac.ix
  (Q g:ℕ) (line:ac)
  (ch:Int.gcd line.H line.K=1)
  (hodd:Odd line.H.natAbs):
  Int.gcd (line.ay Q g).H (line.ay Q g).K=1:=by
 have hHK:Nat.Coprime line.H.natAbs line.K.natAbs:=ch
 have hHpow:Nat.Coprime line.H.natAbs (2^g):=
  hodd.coprime_two_right.pow_right g
 have hHmul:Nat.Coprime line.H.natAbs (2^g*line.K.natAbs):=
  hHpow.mul_right hHK
 have hmulGcd:Int.gcd line.H ((2:ℤ)^g*line.K)=1:=by
  rw [Int.gcd_def]
  simpa [Int.natAbs_mul,Int.natAbs_pow] using hHmul
 change Int.gcd line.H ((2:ℤ)^g*line.K-(Q:ℤ)*line.H)=1
 calc
  Int.gcd line.H ((2:ℤ)^g*line.K-(Q:ℤ)*line.H)=
    Int.gcd ((2:ℤ)^g*line.K-(Q:ℤ)*line.H) line.H:=
   Int.gcd_comm _ _
  _=Int.gcd ((2:ℤ)^g*line.K) line.H:=
   Int.gcd_sub_mul_right_left line.H ((2:ℤ)^g*line.K) Q
  _=Int.gcd line.H ((2:ℤ)^g*line.K):=Int.gcd_comm _ _
  _=1:=hmulGcd
theorem ac.gQ
  (Q:ℕ) (line:ac) (aU:al)
  (ch:Int.gcd line.H line.K=1)
  (hodd:Odd line.H.natAbs):
  Int.gcd (line.ah Q aU).H
   (line.ah Q aU).K=1:=by
 induction aU generalizing line with
 | nil=> exact ch
 | cons g gs ih=>
   simp only [ac.ah]
   apply ih (line.ay Q g)
   ·exact line.ix Q g ch hodd
   ·simpa [ac.ay] using hodd
theorem av.lH
  (Q:ℕ) (am:av)
  (cm:am.Valid Q):Odd am.bD.H.natAbs:=by
 have hden:=am.lz Q cm
 have hformula:=dj Q cm.1 am.bD
  cm.2.2.1
 let d:=Nat.gcd am.q Q
 have hdvd:d ∣ am.q:=Nat.gcd_dvd_left am.q Q
 have hquotDvd:am.q/d ∣ am.q:=by
  refine ⟨d,?_⟩
  exact (Nat.div_mul_cancel hdvd).symm
 have hquotOdd:Odd (am.q/d):=
  Odd.of_dvd_nat cm.2.2.2.2.2.1 hquotDvd
 rw [hformula,hden]
 exact hquotOdd
theorem av.km
  (Q:ℕ) (am:av)
  (cm:am.Valid Q) (r:ℕ):
  Int.gcd (am.bD.ah Q (am.bz.take r)).H
   (am.bD.ah Q (am.bz.take r)).K=1:=by
 exact am.bD.gQ Q
  (am.bz.take r) cm.2.2.1
   (am.lH Q cm)
theorem av.kf
  (Q:ℕ) (am:av)
  (cm:am.Valid Q) (r:ℕ) (hr:r<=am.bz.length):
  let μ:=(am.bD.ah Q (am.bz.take r)).aL Q
  μ∈Set.Ioo (0:ℚ) 1/\μ.den=am.q/\Odd μ.num:=by
 have htrace:
   (am.bD.ah Q (am.bz.take r)).aL Q∈
    av.e5 Q am.bD am.bz:=by
  unfold av.e5
  exact List.mem_map_of_mem (List.mem_range.mpr (by omega))
 have hmem:
   (am.bD.ah Q (am.bz.take r)).aL Q∈
    am.mY:=by
  rw [cm.2.2.2.1]
  exact htrace
 exact cm.2.2.2.2.2.2 _ hmem
theorem av.m8
  (Q:ℕ) (am:av)
  (cm:am.Valid Q):
  aO Q am.bD am.bz:=by
 rw [a7]
 intro r hr
 exact (dL _).2
  (am.kf Q cm r hr).1
theorem k2
  (Q bR:ℕ) (W:aa) (data:aN)
  (cm:data.am.Valid Q) (block:aM)
  (hoccurs:aM.gU data.am block):
  aO Q (aQ Q data block)
   (cc W bR data block):=by
 have hfull:=data.am.m8 Q cm
 have hdecomp:data.am.bz.take block.bK++block.bz++
   b5 data block=data.am.bz:=by
  unfold b5
  calc
   data.am.bz.take block.bK++block.bz++
     data.am.bz.drop (block.bK+block.bz.length)=
    data.am.bz.take block.bK++
     ((data.am.bz.drop block.bK).take block.bz.length++
      (data.am.bz.drop block.bK).drop block.bz.length):=by
       rw [hoccurs.2]
       simp [List.drop_drop,List.append_assoc]
   _=data.am.bz.take block.bK++
     data.am.bz.drop block.bK:=by rw [List.take_append_drop]
   _=data.am.bz:=List.take_append_drop _ _
 have hdecomp':data.am.bz.take block.bK++
   (block.bz++b5 data block)=data.am.bz:=by
  simpa [List.append_assoc] using hdecomp
 rw [←hdecomp',eb] at hfull
 have hafterPrefix:=hfull.2
 rw [eb] at hafterPrefix
 have hafterBlock:aO Q (aQ Q data block)
   (b5 data block):=by
  simpa [ax,aQ] using hafterPrefix.2
 have hprefix:=al.bX
  (b5 data block) (2*W.L+bR)
 rcases hprefix with ⟨rest,hrest⟩
 rw [←hrest,eb] at hafterBlock
 exact hafterBlock.1
theorem me
  (Q bR:ℕ) (W:aa) (data:aN)
  (cm:data.am.Valid Q) (block:aM)
  (hforward:bw W bR<=
   (b5 data block).span)
  (hell:∀ g∈data.am.bz,g<=W.L+bR)
  (hL:1<=W.L):
  2*W.L+bR< (cc W bR data block).span/\
   (cc W bR data block).span<=
    bw W bR/\
   (cc W bR data block).cb:=by
 let suffix:=b5 data block
 let bound:=2*W.L+bR
 have hcross:bound< suffix.span:=by
  have:bound< bw W bR:=by
   unfold bound bw
   omega
  exact this.trans_le hforward
 have hgapSuffix:∀ g∈suffix,g<=W.L+bR:=by
  intro g hg
  apply hell g
  exact List.mem_of_mem_drop hg
 refine ⟨?_,?_,?_⟩
 ·exact al.ez suffix bound hcross
 ·have hupper:=
   al.eD suffix bound (W.L+bR) hgapSuffix
  have hsum:bound+(W.L+bR)=bw W bR:=by
   unfold bound bw
   omega
  change (suffix.bQ bound).span<=bw W bR
  rw [←hsum]
  exact hupper
 ·apply al.iI suffix bound
  intro g hg
  exact cm.2.1 g (List.mem_of_mem_drop hg)
theorem l5
  (am:av) (B:ℝ) (ell Z b0:ℕ)
  (block:aM)
  (hblock:block∈dw am B ell Z b0):
  aM.gU am block/\
   al.et (Nat.ceil (B*ell)) block.bz/\
   Z*block.bz.length<=4*block.span/\
   b0<=al.span
    (am.bz.drop (block.bK+block.bz.length)):=by
 rw [gS] at hblock
 change block∈
  ((a0 0
   (al.dH am.bz
    (Nat.ceil (B*ell))).dk).filter fun block=>
     Z*block.bz.length<=4*block.span/\
     block.bK+block.bz.length<=am.bz.length/\
     b0<=al.span
      (am.bz.drop (block.bK+block.bz.length))) at hblock
 have hbound:0< Nat.ceil (B*ell):=by
  by_contra hzero
  have hboundZero:Nat.ceil (B*ell)=0:=Nat.eq_zero_of_not_pos hzero
  rw [hboundZero] at hblock
  rw [kp] at hblock
  simp [a0] at hblock
 have hfilter:=List.mem_filter.mp hblock
 have hpred:
   Z*block.bz.length<=4*block.span/\
    block.bK+block.bz.length<=am.bz.length/\
    b0<=al.span
     (am.bz.drop (block.bK+block.bz.length)):=
  of_decide_eq_true hfilter.2
 have cu:=al.ho am.bz
  (Nat.ceil (B*ell)) hbound
 have hwordMem:block.bz∈
   (al.dH am.bz (Nat.ceil (B*ell))).dk:=by
  rcases dt 0
    (al.dH am.bz (Nat.ceil (B*ell))).dk
    block hfilter.1 with ⟨aJ,fj,hwords,_⟩
  rw [hwords]
  simp
 refine ⟨?_,cu.2.1 block.bz hwordMem,hpred.1,hpred.2.2⟩
 ·exact fC am
   (al.dH am.bz (Nat.ceil (B*ell))).dk
   (al.dH am.bz (Nat.ceil (B*ell))).a6
   cu.1 block hfilter.1
theorem lN
  (B:ℝ) (ell:ℕ) (block:al)
  (hgreedy:al.et (Nat.ceil (B*ell)) block)
  (hgap:∀ g∈block,g<=ell):
  (block.span:ℝ)<=(B+1)*ell:=by
 have hne:block≠[]:=hgreedy.1
 have hlength:0< block.length:=List.length_pos_iff.mpr hne
 have hprefixNat:block.dropLast.sum< Nat.ceil (B*ell):=by
  simpa [al.dX,List.dropLast_eq_take] using
   hgreedy.2.2 (block.length-1) (by omega)
 have hprefixReal:(block.dropLast.sum:ℝ)< B*ell:=
  (Nat.lt_ceil.mp hprefixNat)
 have hlastNat:block.getLast hne<=ell:=
  hgap (block.getLast hne) (List.getLast_mem hne)
 have hlastReal:(block.getLast hne:ℝ)<=ell:=by exact_mod_cast hlastNat
 have hsplitNat:=congrArg List.sum (List.dropLast_append_getLast hne)
 simp only [List.sum_append,List.sum_singleton] at hsplitNat
 have hsplitReal:(block.span:ℝ)=
   block.dropLast.sum+block.getLast hne:=by
  exact_mod_cast hsplitNat.symm
 rw [hsplitReal]
 nlinarith
theorem i9
  (B:ℝ) (D Z ell:ℕ) (block:aM)
  (hDpow:∃ d:ℕ,D=2^d) (hZpow:∃ z:ℕ,Z=2^z)
  (hell:ell=Nat.ceil (Real.logb 2 (4*D)))
  (hgreedy:al.et (Nat.ceil (B*ell)) block.bz)
  (hgap:∀ g∈block.bz,g<=ell)
  (hlow:Z*block.bz.length<=4*block.span)
  (hpositive:block.bz.cb):
  cG D Z block∈aR D Z B:=by
 have hZpos:0< Z:=by
  rcases hZpow with ⟨z,rfl⟩
  positivity
 have hlower:B*ell<=(block.span:ℝ):=by
  calc
   B*ell<=Nat.ceil (B*ell):=Nat.le_ceil _
   _<=block.span:=by exact_mod_cast hgreedy.2.1
 have hupper:(block.span:ℝ)<=(B+1)*ell:=
  lN B ell block.bz hgreedy hgap
 have hlowReal:(block.bz.length:ℝ)<=4*block.span/Z:=by
  rw [le_div_iff₀ (by positivity:(0:ℝ)< Z)]
  have hcast:(Z:ℝ)*block.bz.length<=4*block.span:=by
   exact_mod_cast hlow
  nlinarith
 refine ⟨?_,rfl,rfl,?_,?_,hlowReal⟩
 ·exact ⟨hDpow,hZpow,rfl,rfl,hpositive⟩
 ·simpa [cG,aM.span,hell] using hlower
 ·simpa [cG,aM.span,hell] using hupper
theorem aM.nE
  (am:av) (block:aM)
  (hoccurs:block.gU am) {g:ℕ} (hg:g∈block.bz):
  g∈am.bz:=by
 have htake:g∈(am.bz.drop block.bK).take block.bz.length:=by
  rw [hoccurs.2]
  exact hg
 exact List.mem_of_mem_drop (List.mem_of_mem_take htake)
theorem mu
  (Q:ℕ) (W:aa) (Z0 k:ℕ)
  (data:aN) (cu:data.Valid Q W Z0 k)
  (block:aM) (hoccurs:block.gU data.am)
  (hne:block.bz≠[]):
  bV W k data block< W.m:=by
 have hindex:=hU Q W Z0 k data cu block
  hoccurs [] List.nil_prefix
 have hlen:0< block.bz.length:=List.length_pos_iff.mpr hne
 rw [aa.m]
 unfold bV
 have hsk:=cu.1
 simp only [List.length_nil,Nat.add_zero] at hindex
 omega
theorem m3
  (Q:ℕ) (W:aa) (data:aN) (b4:ℝ)
  (cm:data.am.Valid Q) (block:aM)
  (hstep:(data.am.bD.H:ℝ)<=
   b4*W.X/aD W):
  ((ax Q data block).aq.H:ℝ)<=
   b4*W.X/aD W:=by
 have ch:=data.am.km Q cm block.bK
 have hprimitiveRaw:Int.gcd (ax Q data block).H
   (ax Q data block).K=1:=by
  simpa [ax] using ch
 have hcanonical:
   ((ax Q data block).aq.H:ℤ)=
    (ax Q data block).H:=by
  rw [(ax Q data block).c5]
  simp [ac.a3,ac.bu,hprimitiveRaw]
 have hcanonicalReal:
   ((ax Q data block).aq.H:ℝ)=
    ((ax Q data block).H:ℝ):=by exact_mod_cast hcanonical
 rw [hcanonicalReal]
 simpa [ax,ac.gh] using hstep
theorem mC
  (Q D Z:ℕ) (hQ:0< Q) (data:aN)
  (cm:data.am.Valid Q) (block:aM)
  (hoccurs:block.gU data.am)
  (hDle:D<=data.am.q) (hqD:data.am.q< 2*D):
  kq Q (ax Q data block) (cG D Z block)/\
   fq Q
    (ax Q data block).aq
    (cG D Z block)/\
   aZ Q (ax Q data block) block.bz
    (aQ Q data block):=by
 have hoffset:block.bK<=data.am.bz.length:=
  le_trans (Nat.le_add_right block.bK block.bz.length) hoccurs.1
 have hrawData:=data.am.kf Q cm block.bK hoffset
 have hrawDen:((ax Q data block).aL Q).den=data.am.q:=by
  simpa [ax] using hrawData.2.1
 have dC:aZ Q (ax Q data block) block.bz
   (aQ Q data block):=by
  rw [aP]
  rfl
 have htakeEnd:data.am.bz.take (block.bK+block.bz.length)=
   data.am.bz.take block.bK++block.bz:=by
  calc
   data.am.bz.take (block.bK+block.bz.length)=
     data.am.bz.take block.bK++
      (data.am.bz.drop block.bK).take block.bz.length:=
    List.take_add
   _=data.am.bz.take block.bK++block.bz:=by rw [hoccurs.2]
 have hendData:=data.am.kf Q cm
  (block.bK+block.bz.length) hoccurs.1
 have hendSlope:
   (aQ Q data block).aL Q=
    (data.am.bD.ah Q
     (data.am.bz.take (block.bK+block.bz.length))).aL Q:=by
  unfold aQ ax
  rw [htakeEnd,ac.cO]
 have hendInteriorRat:(aQ Q data block).aL Q∈
   Set.Ioo (0:ℚ) 1:=by
  rw [hendSlope]
  exact hendData.1
 have hendInteriorReal:((aQ Q data block).aL Q:ℝ)∈
   Set.Ioo (0:ℝ) 1:=by
  exact ⟨by exact_mod_cast hendInteriorRat.1,by exact_mod_cast hendInteriorRat.2⟩
 have hcanonicalSlope:=
  (ax Q data block).cA Q hQ
 have hslopeAfter:
   e6 block.bz
     ((ax Q data block).aq.aL Q:ℝ)=
    ((aQ Q data block).aL Q:ℝ):=by
  rw [hcanonicalSlope]
  exact (ac.iY Q hQ
   (ax Q data block) block.bz).symm
 refine ⟨?_,?_,dC⟩
 ·exact ⟨by simpa [cG,hrawDen] using hDle,
   by simpa [cG,hrawDen] using hqD,
   ⟨aQ Q data block,dC⟩⟩
 ·refine ⟨?_,?_,?_⟩
  ·simpa [cG,hcanonicalSlope,hrawDen] using hDle
  ·simpa [cG,hcanonicalSlope,hrawDen] using hqD
  ·change e6 block.bz
    ((ax Q data block).aq.aL Q:ℝ)∈
     Set.Ioo (0:ℝ) 1
   rw [hslopeAfter]
   exact hendInteriorReal
theorem iz
  (Q bR:ℕ) (hQ:0< Q) (W:aa) (Z0 k:ℕ)
  (aw:aW) (data:aN)
  (b4:ℝ) (block:aM)
  (hden:W.ar.eta.den=Q)
  (cn:aw k=some data)
  (cu:data.Valid Q W Z0 k)
  (hstep:(data.am.bD.H:ℝ)<=
   b4*W.X/aD W)
  (hellCap:bx aw k<=W.L+bR)
  (hL:1<=W.L)
  (hblock:block∈dw data.am W.af.B
   (bx aw k) (b6 aw k)
   (bw W bR)):
  ca Q bR W.af.B b4 W Z0 aw
   (cG (bP aw k)
    (b6 aw k) block) (k,block):=by
 let D:=bP aw k
 let Z:=b6 aw k
 let ell:=bx aw k
 have cm:data.am.Valid Q:=cu.2.2.2.2.1
 have hqpos:0< data.am.q:=lt_trans (by omega) cm.2.2.2.2.1
 have hD:D=dI data.am.q:=by
  simp [D,bP,cn]
 have hZ:Z=gE data.am.span data.am.cS:=by
  simp [Z,b6,cn]
 have hDle:D<=data.am.q:=by
  rw [hD]
  exact jj hqpos
 have hqD:data.am.q< 2*D:=by
  rw [hD]
  exact eV _
 have hell:ell=Nat.ceil (Real.logb 2 (4*D)):=by rfl
 have hgapEll:∀ g∈data.am.bz,g<=ell:=by
  rw [hell]
  exact data.am.mL Q D hQ cm hqD
 have hspec:=l5 data.am W.af.B ell Z
  (bw W bR) block (by simpa [ell,Z] using hblock)
 rcases hspec with ⟨hoccurs,hgreedy,hlow,hforward⟩
 have hblockPositive:block.bz.cb:=by
  intro g hg
  exact cm.2.1 g (block.nE data.am hoccurs hg)
 have hblockGap:∀ g∈block.bz,g<=ell:=by
  intro g hg
  exact hgapEll g (block.nE data.am hoccurs hg)
 have hDpow:∃ d:ℕ,D=2^d:=by
  rw [hD]
  exact fY _
 have hZpow:∃ z:ℕ,Z=2^z:=by
  rw [hZ]
  unfold gE
  exact fY _
 have hcandidate:cG D Z block∈aR D Z W.af.B:=
  i9 W.af.B D Z ell block hDpow
   hZpow hell hgreedy hblockGap hlow hblockPositive
 have hoffset:bV W k data block< W.m:=
  mu Q W Z0 k data cu block hoccurs hgreedy.1
 have ch:Int.gcd (ax Q data block).H
   (ax Q data block).K=1:=by
  simpa [ax] using
   data.am.km Q cm block.bK
 have hcanonicalStep:=m3 Q W data b4 cm block hstep
 obtain ⟨hlineRealizes,hgeometricRealizes,hblockTrajectory⟩:=
  mC Q D Z hQ data cm block hoccurs hDle hqD
 have hgapCap:∀ g∈data.am.bz,g<=W.L+bR:=by
  intro g hg
  exact (hgapEll g hg).trans (by simpa [ell] using hellCap)
 obtain ⟨hforwardLower,hforwardUpper,hforwardPositive⟩:=
  me Q bR W data cm block hforward hgapCap hL
 have hforwardInterior:=
  k2 Q bR W data cm block hoccurs
 obtain ⟨t,hparameter⟩:=kc Q W Z0 k hden data
  cu block hoccurs hoffset
 refine ⟨data,t,?_,hparameter⟩
 refine ⟨cn,cu,cu.2.2.1,?_,hoccurs,hoffset,?_,?_,?_,
  ch,rfl,hcanonicalStep,?_,?_,hblockTrajectory,
  hforwardLower,hforwardUpper,hforwardPositive,hforwardInterior⟩
 ·simpa [ell,Z,lC,cG] using hblock
 ·simpa [D,Z,cG] using hcandidate
 ·simp [cG]
 ·rfl
 ·simpa [D,Z] using hlineRealizes
 ·simpa [D,Z] using hgeometricRealizes
def cT (W:aa) (Z0:ℕ):ℝ:=
 eP W (a1 W Z0)
  (dn W Z0)
theorem kP
  {r:ℝ} (hr0:0<=r) (hr1:r< 1) (n:ℕ):
  (∑' i:ℕ,if n<=i then r^i else 0)=r^n*(1-r)⁻¹:=by
 have hsummable:Summable (fun i:ℕ↦if n<=i then r^i else 0):=by
  refine ((summable_geometric_of_lt_one hr0 hr1).indicator
   {i:ℕ | n<=i}).congr ?_
  intro i
  simp [Set.indicator_apply]
 have hprefix:
   (∑ i∈Finset.range n,if n<=i then r^i else 0)=0:=by
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Finset.mem_range] at hi
  simp [Nat.not_le.mpr hi]
 rw [←hsummable.sum_add_tsum_nat_add n,hprefix,zero_add]
 simp only [Nat.le_add_left,if_true,pow_add]
 rw [tsum_mul_right,tsum_geometric_of_lt_one hr0 hr1,mul_comm]
theorem gk
  (s:Finset ℕ) {r:ℝ} (hr0:0<=r) (hr1:r< 1) (n:ℕ)
  (hmin:∀ i∈s,n<=i):
  (∑ i∈s,r^i)<=r^n*(1-r)⁻¹:=by
 have hsummable:Summable (fun i:ℕ↦if n<=i then r^i else 0):=by
  refine ((summable_geometric_of_lt_one hr0 hr1).indicator
   {i:ℕ | n<=i}).congr ?_
  intro i
  simp [Set.indicator_apply]
 calc
  (∑ i∈s,r^i)=∑ i∈s,(if n<=i then r^i else 0):=by
   apply Finset.sum_congr rfl
   intro i hi
   simp [hmin i hi]
  _<=∑' i:ℕ,(if n<=i then r^i else 0):=by
   exact hsummable.sum_le_tsum s (fun i _↦by positivity)
  _=r^n*(1-r)⁻¹:=kP hr0 hr1 n
theorem jT
  {α:Type*} (s:Finset α) (exponent:α->ℕ)
  {r:ℝ} (hr0:0<=r) (hr1:r< 1) (n:ℕ)
  (hinj:Set.InjOn exponent s)
  (hmin:∀ a∈s,n<=exponent a):
  (∑ a∈s,r^exponent a)<=r^n*(1-r)⁻¹:=by
 classical
 calc
  (∑ a∈s,r^exponent a)=
    ∑ i∈s.image exponent,r^i:=
   (Finset.sum_image hinj).symm
  _<=r^n*(1-r)⁻¹:=by
   apply gk (s.image exponent) hr0 hr1 n
   intro i hi
   obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hi
   exact hmin a ha
theorem ju
  (s:Finset ℕ) (eA:ℕ->ℝ) (C:ℝ) (hC:0<=C)
  {r:ℝ} (hr0:0<=r) (hr1:r< 1) (n:ℕ)
  (hmin:∀ i∈s,n<=i)
  (hweight:∀ i∈s,eA i<=C*r^i):
  (∑ i∈s,eA i)<=C*(r^n*(1-r)⁻¹):=by
 calc
  (∑ i∈s,eA i)<=∑ i∈s,C*r^i:=
   Finset.sum_le_sum hweight
  _=C*∑ i∈s,r^i:=by
   rw [Finset.mul_sum]
  _<=C*(r^n*(1-r)⁻¹):=
   mul_le_mul_of_nonneg_left
    (gk s hr0 hr1 n hmin) hC
def bU:ℝ:=(√2)⁻¹
theorem eZ:0<=bU:=by
 unfold bU
 positivity
theorem mO:0< bU:=by
 unfold bU
 positivity
theorem e0:bU< 1:=by
 unfold bU
 exact (inv_lt_one₀ (Real.sqrt_pos.2 (by norm_num))).2 Real.one_lt_sqrt_two
theorem md:bU<=1:=
 e0.le
theorem lb:bU^2=(1:ℝ)/2:=by
 unfold bU
 rw [inv_pow,Real.sq_sqrt (by norm_num:(0:ℝ)<=2)]
 norm_num
def aF:ℝ:=√bU
theorem d4:0<=aF:=by
 unfold aF
 exact Real.sqrt_nonneg _
theorem lG:0< aF:=by
 unfold aF
 exact Real.sqrt_pos.2 mO
theorem hO:aF< 1:=by
 unfold aF
 calc
  √bU< √(1:ℝ):=
   Real.sqrt_lt_sqrt eZ e0
  _=1:=Real.sqrt_one
theorem eL:aF<=1:=
 hO.le
theorem jl:
  aF^2=bU:=by
 unfold aF
 exact Real.sq_sqrt eZ
theorem kS:
  aF^4=(1:ℝ)/2:=by
 calc
  aF^4=(aF^2)^2:=by
   ring
  _=bU^2:=by rw [jl]
  _=(1:ℝ)/2:=lb
theorem iJ (Z:ℕ):
  bU^(Z/2)<=
   aF⁻¹*aF^Z:=by
 apply (le_inv_mul_iff₀ lG).2
 calc
  aF*bU^(Z/2)=
    aF^(2*(Z/2)+1):=by
   rw [pow_add,pow_mul,jl,pow_one]
   ring
  _<=aF^Z:=
   pow_le_pow_of_le_one d4
    eL (by omega)
theorem jp (Z₀:ℕ):
  aF^(Z₀/32)<=
   ((1:ℝ)/2)^(Z₀/128):=by
 calc
  aF^(Z₀/32)<=
    aF^(4*(Z₀/128)):=
   pow_le_pow_of_le_one d4
    eL (by omega)
  _=((1:ℝ)/2)^(Z₀/128):=by
   rw [pow_mul,kS]
theorem n7 (d:ℕ):
  √((2:ℝ)^d)=(√2)^d:=by
 induction d with
 | zero=> simp
 | succ d ih=>
   rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
theorem ko (d:ℕ):
  1/√(((2^d:ℕ):ℝ))=bU^d:=by
 rw [Nat.cast_pow,Nat.cast_ofNat,n7]
 simp [bU,div_eq_mul_inv]
theorem mg
  (exponents:Finset ℕ) (n:ℕ)
  (hmin:∀ d∈exponents,n<=d):
  (∑ d∈exponents,1/√(((2^d:ℕ):ℝ)))<=
   bU^n*(1-bU)⁻¹:=by
 simp_rw [ko]
 exact gk exponents eZ
  e0 n hmin
def bL:ℝ:=(1-bU)⁻¹
theorem eU:0< bL:=by
 unfold bL
 exact inv_pos.mpr (sub_pos.mpr e0)
def d7 (Z₀:ℕ):ℝ:=
 bL*((1:ℝ)/2)^(Z₀/128)
theorem ms (Z₀:ℕ):0<=d7 Z₀:=by
 unfold d7
 exact mul_nonneg eU.le (pow_nonneg (by norm_num) _)
theorem kR:
  Tendsto d7 atTop (𝓝 0):=by
 change Tendsto
  (fun Z₀:ℕ↦bL*((1:ℝ)/2)^(Z₀/128))
  atTop (𝓝 0)
 have hdiv:Tendsto (fun Z₀:ℕ↦Z₀/128) atTop atTop:=
  Nat.tendsto_div_const_atTop (by norm_num)
 have hpow:Tendsto (fun n:ℕ↦((1:ℝ)/2)^n) atTop (𝓝 0):=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
 have hconst:
   Tendsto (fun _:ℕ↦bL) atTop
    (𝓝 bL):=
  tendsto_const_nhds
 simpa only [Function.comp_apply,mul_zero] using
  hconst.mul (hpow.comp hdiv)
theorem l1 (Z₀:ℕ):
  2*(Z₀/128)<=Z₀/64:=by
 omega
theorem kx (Z₀:ℕ):
  bU^(Z₀/64)<=
   ((1:ℝ)/2)^(Z₀/128):=by
 calc
  bU^(Z₀/64)<=
    bU^(2*(Z₀/128)):=
   pow_le_pow_of_le_one eZ md
    (l1 Z₀)
  _=((1:ℝ)/2)^(Z₀/128):=by
   rw [pow_mul,lb]
theorem mh
  (exponents:Finset ℕ) (Z₀:ℕ)
  (hmin:∀ d∈exponents,Z₀/64<=d):
  (∑ d∈exponents,1/√(((2^d:ℕ):ℝ)))<=
   d7 Z₀:=by
 calc
  (∑ d∈exponents,1/√(((2^d:ℕ):ℝ)))<=
    bU^(Z₀/64)*bL:=by
   simpa only [bL] using
    mg exponents (Z₀/64) hmin
  _<=((1:ℝ)/2)^(Z₀/128)*bL:=by
   exact mul_le_mul_of_nonneg_right (kx Z₀)
    eU.le
  _=d7 Z₀:=by
   simp only [d7]
   ring
theorem kF
  (keys:Finset (ℕ × ℕ)) (exponent:ℕ × ℕ->ℕ) (Z₀:ℕ)
  (hdyadic:∀ key∈keys,key.1=2^exponent key)
  (hcutoff:∀ key∈keys,Z₀/32<=key.2)
  (hlower:∀ key∈keys,key.2/2<=exponent key):
  (∑ key∈keys,1/√((key.1:ℝ)))<=
   aF⁻¹*(1-aF)⁻¹*
    d7 Z₀:=by
 let zBands:Finset ℕ:=keys.image Prod.snd
 let fiberWeight:ℕ->ℝ:=fun Z↦
  ∑ key∈keys with key.2=Z,1/√((key.1:ℝ))
 have hratioInv:0<=aF⁻¹:=
  inv_nonneg.mpr d4
 have houterTailInv:0<=(1-aF)⁻¹:=
  inv_nonneg.mpr (sub_nonneg.mpr eL)
 have hsingleConstant:
   0<=aF⁻¹*bL:=
  mul_nonneg hratioInv eU.le
 have hfiber (Z:ℕ) (hZ:Z∈zBands):
   fiberWeight Z<=
    (aF⁻¹*bL)*
     aF^Z:=by
  let fiber:Finset (ℕ × ℕ):=keys.filter fun key↦key.2=Z
  have hinj:Set.InjOn exponent fiber:=by
   intro a ha b hb hab
   have ha':=Finset.mem_filter.mp ha
   have hb':=Finset.mem_filter.mp hb
   apply Prod.ext
   ·rw [hdyadic a ha'.1,hdyadic b hb'.1,hab]
   ·exact ha'.2.trans hb'.2.symm
  have hmin:∀ key∈fiber,Z/2<=exponent key:=by
   intro key hkey
   have hkey':=Finset.mem_filter.mp hkey
   simpa only [hkey'.2] using hlower key hkey'.1
  have hrewrite:
    fiberWeight Z=∑ key∈fiber,bU^exponent key:=by
   apply Finset.sum_congr rfl
   intro key hkey
   have hkey':=Finset.mem_filter.mp hkey
   rw [hdyadic key hkey'.1,ko]
  rw [hrewrite]
  calc
   (∑ key∈fiber,bU^exponent key)<=
     bU^(Z/2)*bL:=by
    simpa only [bL] using
     jT fiber exponent
      eZ e0 (Z/2) hinj hmin
   _<=
     (aF⁻¹*aF^Z)*
      bL:=
    mul_le_mul_of_nonneg_right
     (iJ Z)
     eU.le
   _=(aF⁻¹*bL)*
     aF^Z:=by ring
 have hzMin:∀ Z∈zBands,Z₀/32<=Z:=by
  intro Z hZ
  obtain ⟨key,hkey,rfl⟩:=Finset.mem_image.mp hZ
  exact hcutoff key hkey
 calc
  (∑ key∈keys,1/√((key.1:ℝ)))=
    ∑ Z∈zBands,fiberWeight Z:=by
   symm
   exact Finset.sum_fiberwise_of_maps_to
    (s:=keys) (t:=zBands) (g:=Prod.snd) (M:=ℝ)
    (fun key hkey↦Finset.mem_image_of_mem Prod.snd hkey)
    (fun key↦1/√((key.1:ℝ)))
  _<=(aF⁻¹*bL)*
    (aF^(Z₀/32)*
     (1-aF)⁻¹):=
   ju zBands fiberWeight
    (aF⁻¹*bL) hsingleConstant
    d4 hO (Z₀/32)
    hzMin hfiber
  _<=(aF⁻¹*bL)*
    (((1:ℝ)/2)^(Z₀/128)*
     (1-aF)⁻¹):=by
   apply mul_le_mul_of_nonneg_left _ hsingleConstant
   exact mul_le_mul_of_nonneg_right
    (jp Z₀) houterTailInv
  _=aF⁻¹*(1-aF)⁻¹*
    d7 Z₀:=by
   rw [d7]
   ac_rfl
theorem kj (cBand:ℝ) (hcBand:0< cBand):
  ∃ Zc:ℕ,∀ {Z d:ℕ},Zc<=Z->
   cBand*(2:ℝ)^Z<=(2:ℝ)^d->Z/2<=d:=by
 obtain ⟨K,hK⟩:=
  pow_unbounded_of_one_lt cBand⁻¹ (by norm_num:(1:ℝ)< 2)
 refine ⟨2*K,?_⟩
 intro Z d hZ hband
 have hpow:(2:ℝ)^Z<=(2:ℝ)^(K+d):=by
  calc
   (2:ℝ)^Z<=cBand⁻¹*(2:ℝ)^d:=
    (le_inv_mul_iff₀ hcBand).2 hband
   _<=(2:ℝ)^K*(2:ℝ)^d:=
    mul_le_mul_of_nonneg_right hK.le (by positivity)
   _=(2:ℝ)^(K+d):=by rw [pow_add]
 have hZd:Z<=K+d:=
  (pow_le_pow_iff_right₀ (by norm_num:(1:ℝ)< 2)).mp hpow
 omega
theorem gw
  (cBand:ℝ) (hcBand:0< cBand):
  ∃ Zc:ℕ,∀ (keys:Finset (ℕ × ℕ))
   (exponent:ℕ × ℕ->ℕ) (Z₀:ℕ),
   (∀ key∈keys,key.1=2^exponent key)->
   (∀ key∈keys,Z₀/32<=key.2)->
   (∀ key∈keys,Zc<=key.2)->
   (∀ key∈keys,
    cBand*(2:ℝ)^key.2<=(key.1:ℝ))->
   (∑ key∈keys,1/√((key.1:ℝ)))<=
    aF⁻¹*(1-aF)⁻¹*
     d7 Z₀:=by
 obtain ⟨Zc,hZc⟩:=kj cBand hcBand
 refine ⟨Zc,?_⟩
 intro keys exponent Z₀ hdyadic hcutoff hlarge hband
 apply kF keys exponent Z₀ hdyadic hcutoff
 intro key hkey
 apply hZc (hlarge key hkey)
 have h:=hband key hkey
 rw [hdyadic key hkey,Nat.cast_pow,Nat.cast_ofNat] at h
 exact h
def f6 (B:ℝ):ℕ:=
 64*(5+2*Nat.ceil (B+1))
def cZ (B cd:ℝ):ℕ:=
 Nat.ceil (f6 B/cd)+1
theorem jO
  (W:aa) (gap:dF W.ar.eta.den)
  (aw:aW) (e:az)
  (data:aN) (Z0:ℕ) (cd:ℝ)
  (hkappa:0< cd)
  (hlevel:max 1 gap.bR<=W.L)
  (hcutoff:cZ W.af.B cd<=Z0)
  (hm:cd*W.L< W.m)
  (hlargePair:(W.m:ℝ)*Z0< W.a2 e)
  (hspan:W.a2 e/16<=data.am.span)
  (hell:bx aw e.1<=W.L+gap.bR):
  4*(cz W gap e.1+
   Nat.ceil ((W.af.B+1)*bx aw e.1))<=
    data.am.span:=by
 let C:=Nat.ceil (W.af.B+1)
 let A:=cz W gap e.1+
  Nat.ceil ((W.af.B+1)*bx aw e.1)
 let K:=f6 W.af.B
 have hLone:1<=W.L:=(le_max_left _ _).trans hlevel
 have hgapL:gap.bR<=W.L:=(le_max_right _ _).trans hlevel
 have hCbound:W.af.B+1<=(C:ℝ):=by
  exact Nat.le_ceil _
 have hcap:Nat.ceil ((W.af.B+1)*
   bx aw e.1)<=C*bx aw e.1:=by
  rw [Nat.ceil_le]
  have hellNonneg:(0:ℝ)<=bx aw e.1:=by positivity
  have hmul:=mul_le_mul_of_nonneg_right hCbound hellNonneg
  exact_mod_cast hmul
 have hforward:cz W gap e.1<=5*W.L:=by
  simp only [cz,bw]
  omega
 have hellTwo:bx aw e.1<=2*W.L:=by omega
 have hALinear:A<=(5+2*C)*W.L:=by
  dsimp [A]
  calc
   cz W gap e.1+
     Nat.ceil ((W.af.B+1)*bx aw e.1)<=
     5*W.L+C*bx aw e.1:=
    Nat.add_le_add hforward hcap
   _<=5*W.L+C*(2*W.L):=
    Nat.add_le_add_left (Nat.mul_le_mul_left C hellTwo) _
   _=(5+2*C)*W.L:=by ring
 have hKLinear:64*A<=K*W.L:=by
  calc
   64*A<=64*((5+2*C)*W.L):=
    Nat.mul_le_mul_left 64 hALinear
   _=K*W.L:=by
    simp [K,f6,C]
    ring
 have hKappaCutoff:(K:ℝ)< cd*cZ W.af.B cd:=by
  have hcutoffEq:cZ W.af.B cd=
    Nat.ceil ((K:ℝ)/cd)+1:=by
   simp [cZ,K]
  have hquot:(K:ℝ)/cd< cZ W.af.B cd:=by
   rw [hcutoffEq]
   have hle:(K:ℝ)/cd<=
     Nat.ceil ((K:ℝ)/cd):=Nat.le_ceil _
   have hsucc:((Nat.ceil ((K:ℝ)/cd):ℕ):ℝ)<
     ((Nat.ceil ((K:ℝ)/cd)+1:ℕ):ℝ):=by
    exact_mod_cast (Nat.lt_succ_self (Nat.ceil ((K:ℝ)/cd)))
   exact hle.trans_lt hsucc
  simpa only [mul_comm] using (div_lt_iff₀ hkappa).1 hquot
 have hKZ:(K:ℝ)< cd*Z0:=by
  have hcutoffReal:(cZ W.af.B cd:ℝ)<=Z0:=by
   exact_mod_cast hcutoff
  nlinarith [mul_le_mul_of_nonneg_left hcutoffReal hkappa.le]
 have hLpos:(0:ℝ)< W.L:=by exact_mod_cast hLone
 have hKL:(K:ℝ)*W.L< cd*Z0*W.L:=
  mul_lt_mul_of_pos_right hKZ hLpos
 have hmZ:cd*Z0*W.L< (W.m:ℝ)*Z0:=by
  have hZpos:(0:ℝ)< Z0:=by
   have hcutoffPos:0< cZ W.af.B cd:=by
    simp [cZ]
   exact_mod_cast lt_of_lt_of_le hcutoffPos hcutoff
  nlinarith [mul_lt_mul_of_pos_right hm hZpos]
 have h64A:(64*A:ℕ)< W.m*Z0:=by
  have h64AReal:((64*A:ℕ):ℝ)< ((W.m*Z0:ℕ):ℝ):=by
   calc
    ((64*A:ℕ):ℝ)<=((K*W.L:ℕ):ℝ):=by exact_mod_cast hKLinear
    _< cd*Z0*W.L:=by simpa using hKL
    _< (W.m:ℝ)*Z0:=hmZ
    _=((W.m*Z0:ℕ):ℝ):=by norm_num
  exact_mod_cast h64AReal
 have hmassSpan:((W.m*Z0:ℕ):ℝ)< 16*data.am.span:=by
  have hspan16:W.a2 e<=16*(data.am.span:ℝ):=by
   nlinarith
  calc
   ((W.m*Z0:ℕ):ℝ)=(W.m:ℝ)*Z0:=by norm_num
   _< W.a2 e:=hlargePair
   _<=16*(data.am.span:ℝ):=hspan16
 have h64ASpan:64*A< 16*data.am.span:=by
  have hmassSpanNat:W.m*Z0< 16*data.am.span:=by
   exact_mod_cast hmassSpan
  omega
 dsimp [A] at h64ASpan ⊢
 omega
structure a9 (W:aa) (Z0:ℕ) where
 aw:aW
 mo:
  cB W.ar.eta.den W Z0 aw
 gap:dF W.ar.eta.den
 b4:ℝ
 nC:0< b4
 ell:ℕ->ℕ
 gf:ℕ->ℕ
 b0:ℕ->ℕ
 ci:ℕ->ℕ
 blocks:ℕ->List aM
 iR:∀ k,0< ci k
 oe:∀ k,0< gf k
 ow:∀ k,
  ell k=Nat.ceil (Real.logb 2 (4*ci k))
 oj:∀ k,
  b0 k=bw W gap.bR
 nV:∀ e,e∈a1 W Z0->
  ∃ data:aN,
   aw e.1=some data/\
   data.Valid W.ar.eta.den W Z0 e.1/\
   blocks e.1=dw data.am W.af.B
    (ell e.1) (gf e.1) (b0 e.1)
 ml:∀ k,(blocks k).Nodup
 jZ:∀ e,e∈a1 W Z0->
  ∀ block∈blocks e.1,
   ca W.ar.eta.den gap.bR
    W.af.B b4 W Z0 aw
    (cG (ci e.1) (gf e.1) block)
    (e.1,block)
 jb:az->Finset aM
 eA:az->aM->ℝ
 kJ:∀ e,e∈a1 W Z0->
  jb e=(blocks e.1).toFinset
 mZ:∀ e,e∈a1 W Z0->∀ b∈jb e,
  eA e b=aV (W.a2 e) (blocks e.1) b
 nU:∀ e b,0<=eA e b
 jW:∀ e,e∈a1 W Z0->
  (∑ b∈jb e,eA e b)=W.a2 e
 n8:∀ e,e∉a1 W Z0->jb e=∅
structure gC {W:aa} {Z0:ℕ}
  (aj:a9 W Z0) (cBand b4:ℝ)
  (bR:ℕ):Prop where
 oq:0< cBand
 nT:aj.b4=b4
 nF:aj.gap.bR=bR
 mv:∀ e∈a1 W Z0,
  ∃ data:aN,
   aj.aw e.1=some data/\
   data.Valid W.ar.eta.den W Z0 e.1/\
   W.a2 e/16<=data.am.span/\
   1<=data.am.cS/\
   data.am.cS<=W.m/\
   (data.am.bD.H:ℝ)<=
    aj.b4*W.X/aD W
 mr:∀ e∈a1 W Z0,
  ∀ block∈aj.blocks e.1,
   aV (W.a2 e) (aj.blocks e.1) block<=
    32*Nat.ceil ((W.af.B+1)*aj.ell e.1)
 n1:∀ e∈a1 W Z0,
  (aj.blocks e.1 |>.map fun block=>
   aV (W.a2 e) (aj.blocks e.1) block).sum=
    W.a2 e
 mK:∀ e∈a1 W Z0,
  (Z0:ℝ)/32< aj.gf e.1
 lD:∀ e∈a1 W Z0,
  cBand*(2:ℝ)^(aj.gf e.1)<=
   aj.ci e.1
 nj:∀ k,∃ d:ℕ,aj.ci k=2^d
 nY:∀ k,∃ z:ℕ,aj.gf k=2^z
 op:∀ e∈a1 W Z0,
  ∀ block∈aj.blocks e.1,
   cG (aj.ci e.1)
     (aj.gf e.1) block∈
    aR (aj.ci e.1)
     (aj.gf e.1) W.af.B
theorem iW
  (Q:ℕ) (hQ:0< Q) (W:aa) (Z0:ℕ)
  (gap:dF W.ar.eta.den) (b4:ℝ) (hCstep:0< b4)
  (aw:aW)
  (hden:W.ar.eta.den=Q)
  (hselection:cB Q W Z0 aw)
  (hstable:∀ e:az,bC W Z0 e->
   ∃ data:aN,
    aw e.1=some data/\data.Valid Q W Z0 e.1/\
    W.a2 e/16<=data.am.span/\
    1<=data.am.cS/\
    data.am.cS<=W.m/\
    (data.am.bD.H:ℝ)<=
     b4*W.X/aD W)
  (hfrequency:4*(Q:ℝ)*b4<=aD W)
  (hlevel:max 1 gap.bR<=W.L)
  (hcutoff:cZ W.af.B W.aC.cd<=Z0)
  (hm:W.aC.cd*W.L< W.m)
  (cspan:ℝ) (hcspan:0< cspan)
  (hdenSpan:∀ am:av,
   am.Valid Q->0< am.cS->
   cspan*Real.rpow 2
    ((am.span:ℝ)/am.cS)<=am.q):
  ∃ aj:a9 W Z0,
   gC aj (cspan/2) b4 gap.bR:=by
 classical
 let ActiveAnchor:ℕ->Prop:=fun k=>
  ∃ e:az,e.1=k/\bC W Z0 e
 let trimmed:aW:=fun k=>
  if h:ActiveAnchor k then aw k else none
 have htrimmed_of_long (e:az)
   (he:bC W Z0 e):trimmed e.1=aw e.1:=by
  dsimp only [trimmed]
  split
  next=> rfl
  next h=> exact (h ⟨e,rfl,he⟩).elim
 have htrimmed_valid:
   cB Q W Z0 trimmed:=by
  intro k data hdata
  by_cases hk:ActiveAnchor k
  ·have horiginal:aw k=some data:=by
    simpa [trimmed,hk] using hdata
   exact hselection k data horiginal
  ·simp [trimmed,hk] at hdata
 have hstableTrimmed (e:az)
   (he:bC W Z0 e):
   ∃ data:aN,
    trimmed e.1=some data/\data.Valid Q W Z0 e.1/\
    W.a2 e/16<=data.am.span/\
    1<=data.am.cS/\
    data.am.cS<=W.m/\
    (data.am.bD.H:ℝ)<=
     b4*W.X/aD W:=by
  rcases hstable e he with ⟨data,cn,hrest⟩
  exact ⟨data,(htrimmed_of_long e he).trans cn,hrest⟩
 let blocks:ℕ->List aM:=
  dp W trimmed gap
 have pairSpec (e:az) (he:e∈a1 W Z0):
   ∃ data:aN,
    trimmed e.1=some data/\
    data.Valid Q W Z0 e.1/\
    W.a2 e/16<=data.am.span/\
    1<=data.am.cS/\
    data.am.cS<=W.m/\
    (data.am.bD.H:ℝ)<=
     b4*W.X/aD W/\
    (blocks e.1).Nodup/\
    (∀ block∈blocks e.1,
     0<=aV (W.a2 e) (blocks e.1) block)/\
    (∀ block∈blocks e.1,
     aV (W.a2 e) (blocks e.1) block<=
      32*Nat.ceil ((W.af.B+1)*
       bx trimmed e.1))/\
    ((blocks e.1).map (fun block=>
     aV (W.a2 e) (blocks e.1) block)).sum=
      W.a2 e/\
    (Z0:ℝ)/32< b6 trimmed e.1/\
    (cspan/2)*(2:ℝ)^
      (b6 trimmed e.1)<=
     bP trimmed e.1:=by
  change bC W Z0 e at he
  rcases hstableTrimmed e he with
   ⟨data,cn,cu,hspan,hcount,hcountLe,hstep⟩
  have hell:bx trimmed e.1<=W.L+gap.bR:=
   gZ Q gap.bR hQ b4 W Z0 e.1 trimmed
    data cn cu hstep hfrequency
  have hreserve:
    4*(cz W gap e.1+
     Nat.ceil ((W.af.B+1)*bx trimmed e.1))<=
      data.am.span:=
   jO W gap trimmed e data Z0
    W.aC.cd W.aC.fr hlevel hcutoff hm he.1.2
    hspan hell
  have hsparse:=i2 Q hQ W Z0 trimmed gap e
   data cn cu hspan hcount hreserve
  dsimp only at hsparse
  have hblocksEq:blocks e.1=dp W trimmed gap e.1:=rfl
  rw [hblocksEq]
  let Z:=b6 trimmed e.1
  let D:=bP trimmed e.1
  have cm:data.am.Valid Q:=cu.2.2.2.2.1
  have hcountPos:0< data.am.cS:=by omega
  have hcountSpan:data.am.cS<=data.am.span:=by
   rw [av.cS,av.span,
    al.span]
   exact List.length_le_sum_of_one_le data.am.bz fun g hg=>
    cm.2.1 g hg
  have hmean:=lc hcountPos hcountSpan
  have hZeq:Z=gE data.am.span data.am.cS:=by
   simp [Z,b6,cn]
  have hmeanLower:Z*data.am.cS<=data.am.span:=by
   simpa only [hZeq] using hmean.2.1
  have hmeanUpper:data.am.span<
    2*Z*data.am.cS:=by
   simpa only [hZeq] using hmean.2.2
  have hZcut:(Z0:ℝ)/32< Z:=
   lK (m:=W.m) (Z0:=Z0)
    (y:=W.a2 e) (Z:=Z) (by simp [aa.m]) hcountLe
    he.1.2 hspan hmeanUpper
  have hDeq:D=dI data.am.q:=by
   simp [D,bP,cn]
  have hqband:data.am.q< 2*D:=by
   rw [hDeq]
   exact eV _
  have hZavg:(Z:ℝ)<=
    (data.am.span:ℝ)/data.am.cS:=by
   rw [le_div_iff₀ (by positivity:(0:ℝ)< data.am.cS)]
   exact_mod_cast hmeanLower
  have hDlower:=mA
   (cspan:=cspan) (Z:=Z) (D:=D)
   hcspan hZavg (hdenSpan data.am cm hcountPos) hqband
  refine ⟨data,cn,cu,hspan,hcount,hcountLe,hstep,
   hsparse.2.1,hsparse.2.2.1,hsparse.2.2.2.1,hsparse.2.2.2.2,
   ?_,?_⟩
  ·simpa only [Z] using hZcut
  ·simpa only [D,Z] using hDlower
 have hblocks_nodup:∀ k,(blocks k).Nodup:=by
  intro k
  by_cases hk:ActiveAnchor k
  ·rcases hk with ⟨e,heFirst,he⟩
   have heMem:e∈a1 W Z0:=by exact he
   rcases pairSpec e heMem with ⟨data,cn,cu,hspan,
    hcount,hcountLe,hstep,hnodup,hrest⟩
   simpa only [heFirst] using hnodup
  ·simp [blocks,dp,trimmed,hk]
 let jb:az->Finset aM:=fun e=>
  if e∈a1 W Z0 then (blocks e.1).toFinset else ∅
 let eA:az->aM->ℝ:=fun e block=>
  aV (W.a2 e) (blocks e.1) block
 let aj:a9 W Z0:=
  {aw:=trimmed
   mo:=by simpa only [hden] using htrimmed_valid
   gap:=gap
   b4:=b4
   nC:=hCstep
   ell:=bx trimmed
   gf:=b6 trimmed
   b0:=cz W gap
   ci:=bP trimmed
   blocks:=blocks
   iR:=selectedDenominatorBand_pos trimmed
   oe:=selectedMeanGapBand_pos trimmed
   ow:=selectedLogLength_eq trimmed
   oj:=selectedForwardLength_eq W gap
   nV:=by
    intro e he
    rcases pairSpec e he with ⟨data,cn,cu,hrest⟩
    refine ⟨data,cn,by simpa only [hden] using cu,?_⟩
    exact eh W trimmed gap e.1 data
     cn
   ml:=hblocks_nodup
   jZ:=by
    intro e he block hblock
    rcases pairSpec e he with ⟨data,cn,cu,hspan,hcount,
     hcountLe,hstep,hrest⟩
    have heLong:bC W Z0 e:=he
    have hell:bx trimmed e.1<=W.L+gap.bR:=
     gZ Q gap.bR hQ b4 W Z0 e.1 trimmed
      data cn cu hstep hfrequency
    have hblock':block∈dw data.am W.af.B
      (bx trimmed e.1) (b6 trimmed e.1)
      (bw W gap.bR):=by
     have hblocksEq:=eh W trimmed gap
      e.1 data cn
     change block∈dp W trimmed gap e.1 at hblock
     rw [hblocksEq] at hblock
     simpa only [selectedForwardLength_eq] using hblock
    simpa only [hden] using
     iz Q gap.bR hQ W Z0 e.1
      trimmed data b4 block hden cn cu hstep hell
      (le_max_left _ _ |>.trans hlevel) hblock'
   jb:=jb
   eA:=eA
   kJ:=by
    intro e he
    simp [jb,he]
   mZ:=by
    intro e he block hblock
    rfl
   nU:=by
    intro e block
    dsimp only [eA]
    unfold aV
    have hexcess:0<=W.a2 e:=by
     unfold aa.a2
     positivity
    positivity
   jW:=by
    intro e he
    rcases pairSpec e he with ⟨data,cn,cu,hspan,hcount,
     hcountLe,hstep,hnodup,hnonneg,hbound,hsum,hrest⟩
    dsimp only [jb,eA]
    rw [if_pos he]
    rw [List.sum_toFinset _ hnodup]
    exact hsum
   n8:=by
    intro e he
    simp [jb,he]}
 refine ⟨aj,?_⟩
 refine {
  oq:=div_pos hcspan (by norm_num)
  nT:=rfl
  nF:=rfl
  mv:=?_
  mr:=?_
  n1:=?_
  mK:=?_
  lD:=?_
  nj:=?_
  nY:=?_
  op:=?_}
 ·intro e he
  rcases pairSpec e he with ⟨data,cn,cu,hspan,hcount,
   hcountLe,hstep,hrest⟩
  exact ⟨data,cn,by simpa only [hden] using cu,
   hspan,hcount,hcountLe,hstep⟩
 ·intro e he block hblock
  rcases pairSpec e he with ⟨data,cn,cu,hspan,hcount,
   hcountLe,hstep,hnodup,hnonneg,hbound,hsum,hZcut,hDlower⟩
  exact hbound block hblock
 ·intro e he
  rcases pairSpec e he with ⟨data,cn,cu,hspan,hcount,
   hcountLe,hstep,hnodup,hnonneg,hbound,hsum,hZcut,hDlower⟩
  exact hsum
 ·intro e he
  rcases pairSpec e he with ⟨data,cn,cu,hspan,hcount,
   hcountLe,hstep,hnodup,hnonneg,hbound,hsum,hZcut,hDlower⟩
  exact hZcut
 ·intro e he
  rcases pairSpec e he with ⟨data,cn,cu,hspan,hcount,
   hcountLe,hstep,hnodup,hnonneg,hbound,hsum,hZcut,hDlower⟩
  exact hDlower
 ·intro k
  simp only [aj]
  unfold bP
  split
  ·exact ⟨0,by simp⟩
  ·exact fY _
 ·intro k
  simp only [aj]
  unfold b6 gE
  split
  ·exact ⟨0,by simp⟩
  ·exact fY _
 ·intro e he block hblock
  have hsource:=aj.jZ e he block hblock
  rcases hsource with ⟨data,t,hreconstructed,hparameter⟩
  exact hreconstructed.2.2.2.2.2.2.1
theorem f4
  (ad:br):
  ∃ gap:dF ad.Q,∃ b4:ℝ,0< b4/\
   ∃ Zmin:ℕ,∃ cBand:ℝ,0< cBand/\
    ∀ Z0:ℕ,Zmin<=Z0->
     ∀ F:db,F.cW ad->
      ∀ᶠ L:ℕ in atTop,
       ∃ aj:a9 (F.aG L) Z0,
        gC aj cBand b4 gap.bR:=by
 obtain ⟨gap⟩:=fT ad.Q ad.kH
 obtain ⟨b4,hCstep,Zstable,hstable⟩:=
  m7 ad gap
 obtain ⟨cspan,hcspan,hdenSpan⟩:=
  mG ad.Q ad.kH
 let Zmin:=max Zstable
  (cZ ad.af.B ad.aC.cd)
 refine ⟨gap,b4,hCstep,Zmin,cspan/2,
  div_pos hcspan (by norm_num),?_⟩
 intro Z0 hZ0 F hF
 have hZstable:Zstable<=Z0:=
  (le_max_left Zstable
   (cZ ad.af.B ad.aC.cd)).trans hZ0
 have hZcover:
   cZ ad.af.B ad.aC.cd<=Z0:=
  (le_max_right Zstable
   (cZ ad.af.B ad.aC.cd)).trans hZ0
 have hstableEvent:=hstable Z0 hZstable F hF
 have hfrequencyTop:=jn ad F hF
 have hfrequencyEvent:∀ᶠ L:ℕ in atTop,
   4*(ad.Q:ℝ)*b4<=aD (F.aG L):=by
  filter_upwards [tendsto_atTop.1 hfrequencyTop
   (4*(ad.Q:ℝ)*b4+1)] with L hL
  linarith
 filter_upwards [hstableEvent,hfrequencyEvent,
   eventually_ge_atTop (max 1 gap.bR)] with
   L hselection hfrequency hlevel
 rcases hselection with ⟨aw,hselectionValid,hstableSelection⟩
 have hden:(F.aG L).ar.eta.den=ad.Q:=by
  rw [F.g6]
  exact hF.1
 let gapW:dF (F.aG L).ar.eta.den:=
  {bR:=gap.bR
   x0:=gap.x0
   bound:=by
    intro R hR
    exact gap.bound R (hR.trans hden)}
 have hlevelW:max 1 gapW.bR<=(F.aG L).L:=by
  rw [F.du]
  exact hlevel
 have hcutoffW:
   cZ (F.aG L).af.B
     (F.aG L).aC.cd<=Z0:=by
  rw [F.d9,hF.2.1,F.gO,hF.2.2.1]
  exact hZcover
 have hoffset:(F.aG L).s=
   Nat.floor (ad.aC.cd*(L:ℝ)):=by
  rw [F.jY,hF.2.2.1]
 have hmContext:ad.aC.cd*(L:ℝ)<
   ((F.aG L).m:ℝ):=by
  rw [aa.m,hoffset]
  simpa only [Nat.cast_add,Nat.cast_one] using
   (Nat.lt_floor_add_one (ad.aC.cd*(L:ℝ)))
 have hmW:(F.aG L).aC.cd*(F.aG L).L<
   (F.aG L).m:=by
  rw [F.gO,hF.2.2.1,F.du]
  exact hmContext
 exact iW ad.Q ad.kH
  (F.aG L) Z0 gapW b4 hCstep aw hden hselectionValid
  hstableSelection hfrequency hlevelW hcutoffW hmW cspan hcspan hdenSpan
def d3 {W:aa} {Z0:ℕ}
  (aj:a9 W Z0):ℝ≥0∞:=
 ∫⁻ e in a1 W Z0,
  ENNReal.ofReal
   (∑ b∈(aj.blocks e.1).toFinset,
    aV (W.a2 e) (aj.blocks e.1) b)
  ∂aS
theorem mW {W:aa} {Z0:ℕ}
  (aj:a9 W Z0):
  d3 aj=gN (a1 W Z0) W.a2:=by
 unfold d3 gN
 apply setLIntegral_congr_fun (i5 W Z0)
 intro e he
 apply congrArg ENNReal.ofReal
 have hsum:=aj.jW e he
 calc
  (∑ b∈(aj.blocks e.1).toFinset,
    aV (W.a2 e) (aj.blocks e.1) b)=
    ∑ b∈aj.jb e,aj.eA e b:=by
     rw [aj.kJ e he]
     apply Finset.sum_congr rfl
     intro b hb
     symm
     apply aj.mZ e he b
     simpa [aj.kJ e he] using hb
  _=W.a2 e:=hsum
theorem j6
  (W:aa) (charge:ℕ->ℝ)
  (hcharge:∀ k∈W.bH,0<=charge k):
  (∫⁻ e in W.dB,ENNReal.ofReal (charge e.1)
    ∂aS)=
   ENNReal.ofReal
    ((∑ k∈W.bH,charge k)*aK W):=by
 rw [aa.gi]
 unfold aS
 change (∫⁻ e:az,
   ENNReal.ofReal (charge e.1) ∂
    (Measure.count.prod volume).restrict
     (Set.prod (W.bH:Set ℕ) W.bZ))=_
 have hmeasure:
   (Measure.count.prod volume).restrict
     (Set.prod (W.bH:Set ℕ) W.bZ)=
    (Measure.count.restrict (W.bH:Set ℕ)).prod
     (volume.restrict W.bZ):=
  (Measure.prod_restrict (μ:=Measure.count) (ν:=volume)
   (W.bH:Set ℕ) W.bZ).symm
 rw [hmeasure,MeasureTheory.lintegral_prod_symm]
 ·have hsum:
    (∑ k∈W.bH,ENNReal.ofReal (charge k))=
     ENNReal.ofReal (∑ k∈W.bH,charge k):=by
   symm
   apply ENNReal.ofReal_sum_of_nonneg
   intro k hk
   exact hcharge k hk
  simp_rw [MeasureTheory.lintegral_finset]
  simp only [MeasurableSpace.measurableSet_top,Measure.count_singleton',mul_one,
   lintegral_const,MeasurableSet.univ,Measure.restrict_apply,univ_inter]
  have hsumNonneg:0<=∑ k∈W.bH,charge k:=
   Finset.sum_nonneg fun k hk=> hcharge k hk
  have hlength:0<=aK W:=by
   unfold aK
   exact mul_nonneg W.af.la.le (Nat.cast_nonneg _)
  rw [hsum,aa.bZ,ea,Real.volume_Icc]
  have hdiff:
    2*(W.L:ℝ)+W.af.C0+W.af.cI*W.L-
      (2*(W.L:ℝ)+W.af.C0)=aK W:=by
   unfold aK
   ring
  rw [hdiff]
  rw [←ENNReal.ofReal_mul hsumNonneg]
 ·exact ((measurable_of_countable charge).comp measurable_fst).ennreal_ofReal.aemeasurable
theorem mE
  (W:aa) (E:Set az) (hE:E⊆W.dB)
  (charge:ℕ->ℝ) (hcharge:∀ k∈W.bH,0<=charge k)
  (hbound:∀ e∈E,W.a2 e<=charge e.1):
  gN E W.a2<=
   ENNReal.ofReal
    ((∑ k∈W.bH,charge k)*aK W):=by
 unfold gN
 calc
  (∫⁻ e in E,ENNReal.ofReal (W.a2 e) ∂aS)<=
    ∫⁻ e in E,ENNReal.ofReal (charge e.1) ∂aS:=by
   apply setLIntegral_mono
   ·exact ((measurable_of_countable charge).comp measurable_fst).ennreal_ofReal
   ·intro e he
    exact ENNReal.ofReal_le_ofReal (hbound e he)
  _<=∫⁻ e in W.dB,
    ENNReal.ofReal (charge e.1) ∂aS:=
   lintegral_mono_set hE
  _=ENNReal.ofReal
    ((∑ k∈W.bH,charge k)*aK W):=
   j6 W charge hcharge
def de {W:aa} {Z0:ℕ}
  (aj:a9 W Z0)
  (blockBound:ℕ->aM->ℝ) (k:ℕ):ℝ:=
 ∑ b∈(aj.blocks k).toFinset,blockBound k b
theorem gJ
  {W:aa} {Z0:ℕ}
  (aj:a9 W Z0)
  (blockBound:ℕ->aM->ℝ)
  (hboundNonneg:∀ k b,0<=blockBound k b)
  (hcomponentSum:∀ e,e∈a1 W Z0->
   (aj.blocks e.1 |>.map fun b=>
    aV (W.a2 e) (aj.blocks e.1) b).sum=
     W.a2 e)
  (hcomponentBound:∀ e,e∈a1 W Z0->
   ∀ b∈aj.blocks e.1,
    aV (W.a2 e) (aj.blocks e.1) b<=
     blockBound e.1 b):
  cT W Z0<=
   (∑ k∈W.bH,de aj blockBound k)*
    aK W:=by
 let charge:=de aj blockBound
 have hcharge:∀ k∈W.bH,0<=charge k:=by
  intro k _hk
  apply Finset.sum_nonneg
  intro b hb
  exact hboundNonneg k b
 have hpoint:∀ e∈a1 W Z0,W.a2 e<=charge e.1:=by
  intro e he
  rw [←hcomponentSum e he]
  have hlist:=List.sum_toFinset
   (fun b=> aV (W.a2 e) (aj.blocks e.1) b)
   (aj.ml e.1)
  rw [←hlist]
  apply Finset.sum_le_sum
  intro b hb
  apply hcomponentBound e he b
  simpa using hb
 have hmass:=mE W (a1 W Z0)
  (dn W Z0) charge hcharge hpoint
 have hleftTop:gN (a1 W Z0) W.a2≠⊤:=
  (eG W (a1 W Z0)
   (dn W Z0)).n5
 have hsumNonneg:0<=
   (∑ k∈W.bH,de aj blockBound k):=by
  apply Finset.sum_nonneg
  intro k hk
  exact hcharge k hk
 have hlength:0<=aK W:=by
  unfold aK
  exact mul_nonneg W.af.la.le (Nat.cast_nonneg _)
 have hrightNonneg:0<=
   (∑ k∈W.bH,de aj blockBound k)*
    aK W:=mul_nonneg hsumNonneg hlength
 have hrightTop:ENNReal.ofReal
   ((∑ k∈W.bH,de aj blockBound k)*
    aK W)≠⊤:=ENNReal.ofReal_ne_top
 have hto:=(ENNReal.toReal_le_toReal hleftTop hrightTop).2 hmass
 change (gN (a1 W Z0) W.a2).toReal<=_
 simpa [cT,ENNReal.toReal_ofReal hrightNonneg] using hto
theorem f7
  {α β:Type*}
  (s:Set α) (t:Set β) (hs:s.Finite) (ht:t.Finite)
  (f:α->β) (M:ℝ) (_hM:0<=M)
  (hmap:∀ x∈s,f x∈t)
  (hfibre:∀ y∈t,(s∩f ⁻¹' {y}).Finite)
  (hbound:∀ y∈t,((s∩f ⁻¹' {y}).ncard:ℝ)<=M):
  (s.ncard:ℝ)<=(t.ncard:ℝ)*M:=by
 classical
 let fibres:β->Finset α:=fun y=>
  if hy:y∈t then (hfibre y hy).toFinset else ∅
 have hsub:hs.toFinset⊆ht.toFinset.biUnion fibres:=by
  intro x hx
  have hxs:x∈s:=hs.mem_toFinset.mp hx
  have hfx:f x∈t:=hmap x hxs
  rw [Finset.mem_biUnion]
  refine ⟨f x,ht.mem_toFinset.mpr hfx,?_⟩
  simp only [fibres,dif_pos hfx]
  apply (hfibre (f x) hfx).mem_toFinset.mpr
  exact ⟨hxs,rfl⟩
 have hcardNat:hs.toFinset.card<=
   (ht.toFinset.biUnion fibres).card:=Finset.card_le_card hsub
 calc
  (s.ncard:ℝ)=(hs.toFinset.card:ℝ):=by
   rw [Set.ncard_eq_toFinset_card s hs]
  _<=((ht.toFinset.biUnion fibres).card:ℕ):=by exact_mod_cast hcardNat
  _<=(∑ y∈ht.toFinset,(fibres y).card:ℕ):=by
   exact_mod_cast (Finset.card_biUnion_le (s:=ht.toFinset) (t:=fibres))
  _=∑ y∈ht.toFinset,((fibres y).card:ℝ):=by norm_num
  _<=∑ _y∈ht.toFinset,M:=by
   apply Finset.sum_le_sum
   intro y hy
   have hyt:y∈t:=ht.mem_toFinset.mp hy
   simp only [fibres,dif_pos hyt]
   rw [←Set.ncard_eq_toFinset_card (s∩f ⁻¹' {y}) (hfibre y hyt)]
   exact hbound y hyt
  _=(ht.toFinset.card:ℝ)*M:=by simp
  _=(t.ncard:ℝ)*M:=by rw [Set.ncard_eq_toFinset_card t ht]
noncomputable def cl (W:aa) (Z0:ℕ):Finset ℕ:=
 by
  classical
  exact W.bH.filter fun k=> ∃ T:ℝ,(k,T)∈a1 W Z0
noncomputable def c3 {W:aa} {Z0:ℕ}
  (aj:a9 W Z0):Finset (ℕ × aM):=
 by
  classical
  exact (cl W Z0).biUnion fun k=>
   (aj.blocks k).toFinset.image fun b=> (k,b)
noncomputable def ba {W:aa} {Z0:ℕ}
  (aj:a9 W Z0) (D Z:ℕ):
  Finset (ℕ × aM):=
 by
  classical
  exact (c3 aj).filter fun kb=>
   aj.ci kb.1=D/\aj.gf kb.1=Z
theorem ek
  {W:aa} {Z0:ℕ} (aj:a9 W Z0)
  (kb:ℕ × aM):
  kb∈c3 aj↔
   kb.1∈cl W Z0/\kb.2∈aj.blocks kb.1:=by
 classical
 constructor
 ·intro hkb
  rw [c3,Finset.mem_biUnion] at hkb
  rcases hkb with ⟨k,hk,hkb⟩
  rw [Finset.mem_image] at hkb
  rcases hkb with ⟨b,hb,hpair⟩
  have hkEq:k=kb.1:=congrArg Prod.fst hpair
  have hbEq:b=kb.2:=congrArg Prod.snd hpair
  subst k
  subst b
  exact ⟨hk,by simpa using hb⟩
 ·rintro ⟨hk,hb⟩
  rw [c3,Finset.mem_biUnion]
  refine ⟨kb.1,hk,?_⟩
  rw [Finset.mem_image]
  exact ⟨kb.2,by simpa using hb,Prod.ext rfl rfl⟩
theorem js
  {W:aa} {Z0 D Z:ℕ} (M:ℝ) (hM:0<=M)
  (aj:a9 W Z0)
  (hcandidates:(aR D Z W.af.B).Finite)
  (hfibres:∀ σ∈aR D Z W.af.B,
   (cx W.ar.eta.den aj.gap.bR
     W.af.B aj.b4 W Z0 aj.aw σ).Finite/\
    ((cx W.ar.eta.den aj.gap.bR
     W.af.B aj.b4 W Z0 aj.aw σ).ncard:ℝ)<=M):
  ((ba aj D Z).card:ℝ)<=
   ((aR D Z W.af.B).ncard:ℝ)*M:=by
 classical
 let s:Set (ℕ × aM):=
  (ba aj D Z:Finset (ℕ × aM))
 let t:Set bM:=aR D Z W.af.B
 let f:(ℕ × aM)->bM:=fun kb=> cG D Z kb.2
 have hs:s.Finite:=(ba aj D Z).finite_toSet
 have hmap:∀ kb∈s,f kb∈t:=by
  intro kb hkb
  change kb∈ba aj D Z at hkb
  rw [ba,Finset.mem_filter] at hkb
  rcases hkb with ⟨hsourceFinset,hD,hZ⟩
  have hsourceData:=(ek aj kb).mp hsourceFinset
  rw [cl,Finset.mem_filter] at hsourceData
  rcases hsourceData with ⟨⟨_hkAnchor,T,he⟩,hb⟩
  have hsource:=aj.jZ (kb.1,T) he kb.2 hb
  change ca W.ar.eta.den aj.gap.bR
   W.af.B aj.b4 W Z0 aj.aw
    (cG (aj.ci kb.1)
     (aj.gf kb.1) kb.2) kb at hsource
  rcases hsource with ⟨sourceData,tsource,hrec,hparameter⟩
  change cG D Z kb.2∈aR D Z W.af.B
  simpa [hD,hZ,cG] using hrec.2.2.2.2.2.2.1
 have hfibreSubset:∀ σ∈t,(s∩f ⁻¹' {σ})⊆
   cx W.ar.eta.den aj.gap.bR
    W.af.B aj.b4 W Z0 aj.aw σ:=by
  intro σ hσ kb hkb
  rcases hkb with ⟨hkbS,hencode⟩
  change kb∈ba aj D Z at hkbS
  rw [ba,Finset.mem_filter] at hkbS
  rcases hkbS with ⟨hsourceFinset,hD,hZ⟩
  have hsourceData:=(ek aj kb).mp hsourceFinset
  rw [cl,Finset.mem_filter] at hsourceData
  rcases hsourceData with ⟨⟨_hkAnchor,T,he⟩,hb⟩
  have hsource:=aj.jZ (kb.1,T) he kb.2 hb
  change ca W.ar.eta.den aj.gap.bR
   W.af.B aj.b4 W Z0 aj.aw
    (cG (aj.ci kb.1)
     (aj.gf kb.1) kb.2) kb at hsource
  change ca W.ar.eta.den aj.gap.bR
   W.af.B aj.b4 W Z0 aj.aw σ kb
  have hencode':cG D Z kb.2=σ:=by simpa [f] using hencode
  simpa [hD,hZ,hencode'] using hsource
 have hfibreFinite:∀ σ∈t,(s∩f ⁻¹' {σ}).Finite:=by
  intro σ hσ
  exact (hfibres σ hσ).1.subset (hfibreSubset σ hσ)
 have hfibreBound:∀ σ∈t,((s∩f ⁻¹' {σ}).ncard:ℝ)<=M:=by
  intro σ hσ
  calc
   ((s∩f ⁻¹' {σ}).ncard:ℝ)<=
     ((cx W.ar.eta.den aj.gap.bR
      W.af.B aj.b4 W Z0 aj.aw σ).ncard:ℝ):=by
    exact_mod_cast Set.ncard_le_ncard (hfibreSubset σ hσ) (hfibres σ hσ).1
   _<=M:=(hfibres σ hσ).2
 have hcard:=f7
  s t hs hcandidates f M hM hmap hfibreFinite hfibreBound
 simpa [s,t] using hcard
def cw {W:aa} {Z0:ℕ}
  (aj:a9 W Z0) (k:ℕ):ℝ:=
 32*Nat.ceil ((W.af.B+1)*aj.ell k)
def b9 (W:aa) (D:ℕ):ℝ:=
 32*Nat.ceil ((W.af.B+1)*
  Nat.ceil (Real.logb 2 (4*D)))
noncomputable def bc {W:aa} {Z0:ℕ}
  (aj:a9 W Z0):Finset (ℕ × ℕ):=
 (c3 aj).image fun kb=>
  (aj.ci kb.1,aj.gf kb.1)
theorem iX (W:aa) (Z0:ℕ):
  cl W Z0⊆W.bH:=by
 classical
 intro k hk
 rw [cl,Finset.mem_filter] at hk
 exact hk.1
theorem k1
  {W:aa} {Z0:ℕ} (aj:a9 W Z0)
  (f:ℕ × aM->ℝ):
  (∑ kb∈c3 aj,f kb)=
   ∑ k∈cl W Z0,
    ∑ b∈(aj.blocks k).toFinset,f (k,b):=by
 classical
 have hdisjoint:Set.PairwiseDisjoint
   (cl W Z0:Set ℕ)
   (fun k=> (aj.blocks k).toFinset.image fun b=> (k,b)):=by
  intro k hk k' hk' hne
  change Disjoint
   ((aj.blocks k).toFinset.image fun b=> (k,b))
   ((aj.blocks k').toFinset.image fun b=> (k',b))
  rw [Finset.disjoint_left]
  intro kb hkb hkb'
  rcases Finset.mem_image.mp hkb with ⟨b,hb,rfl⟩
  rcases Finset.mem_image.mp hkb' with ⟨b',hb',hpair⟩
  have hfirst:=congrArg Prod.fst hpair
  exact hne (by simpa using hfirst.symm)
 rw [c3,Finset.sum_biUnion hdisjoint]
 apply Finset.sum_congr rfl
 intro k hk
 rw [Finset.sum_image]
 intro b hb b' hb' hpair
 exact congrArg Prod.snd hpair
theorem jx
  {W:aa} {Z0:ℕ} (aj:a9 W Z0):
  (∑ k∈W.bH,
    de aj
     (fun k _=> if k∈cl W Z0 then
      cw aj k else 0) k)=
   ∑ kb∈c3 aj,
    cw aj kb.1:=by
 classical
 let I:=cl W Z0
 let cap:ℕ->ℝ:=cw aj
 have hsubset:I⊆W.bH:=iX W Z0
 have houter:
   (∑ k∈W.bH,
     de aj
      (fun k _=> if k∈I then cap k else 0) k)=
    ∑ k∈I,∑ b∈(aj.blocks k).toFinset,cap k:=by
  calc
   (∑ k∈W.bH,
     de aj
      (fun k _=> if k∈I then cap k else 0) k)=
     ∑ k∈W.bH,
      if k∈I then
       ∑ b∈(aj.blocks k).toFinset,cap k
      else 0:=by
       apply Finset.sum_congr rfl
       intro k hk
       by_cases hkI:k∈I<;>
        simp [de,hkI]
   _=∑ k∈I,∑ b∈(aj.blocks k).toFinset,cap k:=by
    calc
     (∑ k∈W.bH,
       if k∈I then
        ∑ b∈(aj.blocks k).toFinset,cap k
       else 0)=
       ∑ k∈I,
        if k∈I then
         ∑ b∈(aj.blocks k).toFinset,cap k
        else 0:=by
         symm
         apply Finset.sum_subset hsubset
         intro k hkAnchor hkNotI
         simp [hkNotI]
     _=∑ k∈I,
       ∑ b∈(aj.blocks k).toFinset,cap k:=by
        apply Finset.sum_congr rfl
        intro k hkI
        simp [hkI]
 rw [houter]
 rw [k1 aj]
theorem kz
  {W:aa} {Z0:ℕ} (aj:a9 W Z0):
  (∑ kb∈c3 aj,
    cw aj kb.1)=
   ∑ key∈bc aj,
    ((ba aj key.1 key.2).card:ℝ)*
     b9 W key.1:=by
 classical
 let source:=c3 aj
 let key:(ℕ × aM)->ℕ × ℕ:=fun kb=>
  (aj.ci kb.1,aj.gf kb.1)
 let keys:=bc aj
 have hmaps:∀ kb∈source,key kb∈keys:=by
  intro kb hkb
  exact Finset.mem_image.mpr ⟨kb,hkb,rfl⟩
 have hfiber:=Finset.sum_fiberwise_of_maps_to hmaps
  (fun kb=> cw aj kb.1)
 rw [←hfiber]
 have hbandFinset:∀ keyValue:ℕ × ℕ,
   ba aj keyValue.1 keyValue.2=
    source.filter fun kb=> key kb=keyValue:=by
  intro keyValue
  ext kb
  simp [ba,source,key,Prod.ext_iff]
 change (∑ keyValue∈keys,
   ∑ kb∈source with key kb=keyValue,
    cw aj kb.1)=
  ∑ keyValue∈keys,
   ((ba aj
    keyValue.1 keyValue.2).card:ℝ)*
    b9 W keyValue.1
 apply Finset.sum_congr rfl
 intro keyValue hkeyValue
 rw [hbandFinset keyValue]
 calc
  (∑ kb∈source with key kb=keyValue,
    cw aj kb.1)=
    ∑ _kb∈source.filter (fun kb=> key kb=keyValue),
     b9 W keyValue.1:=by
      apply Finset.sum_congr rfl
      intro kb hkb
      have hkey:key kb=keyValue:=(Finset.mem_filter.mp hkb).2
      have hD:aj.ci kb.1=keyValue.1:=
       congrArg Prod.fst hkey
      simp only [cw,b9]
      rw [aj.ow kb.1,hD]
  _=((source.filter fun kb=> key kb=keyValue).card:ℝ)*
     b9 W keyValue.1:=by simp
theorem mP {D:ℕ} (hD:0< D):
  0< Nat.ceil (Real.logb 2 (4*D)):=by
 have hellEq:Nat.ceil (Real.logb 2 (4*D))=
   Nat.clog 2 (4*D):=by
  simpa only [Nat.cast_ofNat,Nat.cast_mul] using
   Real.natCeil_logb_natCast 2 (4*D)
 rw [hellEq,Nat.lt_clog_iff_pow_lt (by omega)]
 simp
 omega
theorem mt (W:aa) {D:ℕ} (hD:0< D):
  b9 W D<=
   32*(W.af.B+2)*
    Nat.ceil (Real.logb 2 (4*D)):=by
 let ell:=Nat.ceil (Real.logb 2 (4*D))
 have hellPos:0< ell:=mP hD
 have hBnonneg:0<=W.af.B+1:=by
  linarith [W.af.ot]
 have hargNonneg:0<=(W.af.B+1)*(ell:ℝ):=
  mul_nonneg hBnonneg (Nat.cast_nonneg _)
 have hceil:(Nat.ceil ((W.af.B+1)*(ell:ℝ)):ℝ)<=
   (W.af.B+2)*ell:=by
  have hlt:=Nat.ceil_lt_add_one hargNonneg
  have hone:(1:ℝ)<=ell:=by exact_mod_cast hellPos
  nlinarith
 unfold b9
 change 32*(Nat.ceil ((W.af.B+1)*(ell:ℝ)):ℝ)<=
  32*(W.af.B+2)*ell
 nlinarith
theorem l8
  {W:aa} {Z0 D Z:ℕ} (hD:0< D)
  (aj:a9 W Z0)
  (hcandidates:(aR D Z W.af.B).Finite)
  (hentropy:
   ((aR D Z W.af.B).ncard:ℝ)*
    Nat.ceil (Real.logb 2 (4*D))<=Real.sqrt D)
  (hfibres:∀ σ∈aR D Z W.af.B,
   (cx W.ar.eta.den aj.gap.bR
     W.af.B aj.b4 W Z0 aj.aw σ).Finite/\
    ((cx W.ar.eta.den aj.gap.bR
     W.af.B aj.b4 W Z0 aj.aw σ).ncard:ℝ)<=
     (W.ar.eta.den:ℝ)*(aj.b4+4)*W.m*W.X/D):
  ((ba aj D Z).card:ℝ)*
    b9 W D<=
   32*(W.af.B+2)*
    ((W.ar.eta.den:ℝ)*(aj.b4+4)*W.m*W.X)/
     Real.sqrt D:=by
 let ell:ℝ:=Nat.ceil (Real.logb 2 (4*D))
 let N:ℝ:=(aR D Z W.af.B).ncard
 let C:ℝ:=
  (W.ar.eta.den:ℝ)*(aj.b4+4)*W.m*W.X
 let K:ℝ:=32*(W.af.B+2)*C
 have hC:0<=C:=by
  dsimp [C]
  have hstep:0<=aj.b4+4:=by
   linarith [aj.nC]
  positivity
 have hK:0<=K:=by
  dsimp [K]
  have hB:0<=W.af.B+2:=by
   linarith [W.af.ot]
  positivity
 have hDreal:(0:ℝ)< D:=by positivity
 have hsqrtPos:0< Real.sqrt D:=Real.sqrt_pos.2 hDreal
 have hcard:((ba aj D Z).card:ℝ)<=
   N*(C/D):=by
  apply js (C/D)
   (div_nonneg hC hDreal.le) aj hcandidates
  intro σ hσ
  simpa [C] using hfibres σ hσ
 have hcap:b9 W D<=
   32*(W.af.B+2)*ell:=by
  simpa [ell] using mt W hD
 have hcapNonneg:0<=b9 W D:=by
  unfold b9
  positivity
 have hNnonneg:0<=N:=by
  dsimp [N]
  positivity
 have hellNonneg:0<=ell:=by
  dsimp [ell]
  positivity
 have hupperNonneg:0<=32*(W.af.B+2)*ell:=by
  have hB:0<=W.af.B+2:=by
   linarith [W.af.ot]
  positivity
 have hNell:N*ell<=Real.sqrt D:=by
  simpa [N,ell] using hentropy
 have hsq:Real.sqrt D*Real.sqrt D=(D:ℝ):=by
  nlinarith [Real.sq_sqrt (show (0:ℝ)<=D by positivity)]
 calc
  ((ba aj D Z).card:ℝ)*
     b9 W D<=
    (N*(C/D))*(32*(W.af.B+2)*ell):=by
   exact mul_le_mul hcard hcap hcapNonneg
    (mul_nonneg hNnonneg (div_nonneg hC hDreal.le))
  _=K*(N*ell)/D:=by
   dsimp [K]
   ring
  _<=K*Real.sqrt D/D:=by
   exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hNell hK) hDreal.le
  _=K/Real.sqrt D:=by
   calc
    K*Real.sqrt D/(D:ℝ)=
      K*Real.sqrt D/(Real.sqrt D*Real.sqrt D):=by
     exact congrArg (fun x:ℝ=> K*Real.sqrt D/x) hsq.symm
    _=K/Real.sqrt D:=by field_simp
  _=32*(W.af.B+2)*
    ((W.ar.eta.den:ℝ)*(aj.b4+4)*W.m*W.X)/
     Real.sqrt D:=by rfl
theorem a9.nt
  {W:aa} {Z0:ℕ} (aj:a9 W Z0)
  (e:az) (he:e∈a1 W Z0):
  (aj.blocks e.1 |>.map fun b=>
   aV (W.a2 e) (aj.blocks e.1) b).sum=
    W.a2 e:=by
 rw [←List.sum_toFinset _ (aj.ml e.1)]
 have hsum:=aj.jW e he
 calc
  (∑ b∈(aj.blocks e.1).toFinset,
    aV (W.a2 e) (aj.blocks e.1) b)=
    ∑ b∈aj.jb e,aj.eA e b:=by
   rw [aj.kJ e he]
   apply Finset.sum_congr rfl
   intro b hb
   symm
   apply aj.mZ e he b
   simpa [aj.kJ e he] using hb
  _=W.a2 e:=hsum
theorem jR
  {W:aa} {Z0:ℕ}
  (aj:a9 W Z0)
  (hcomponentCap:∀ e,e∈a1 W Z0->
   ∀ b∈aj.blocks e.1,
    aV (W.a2 e) (aj.blocks e.1) b<=
     cw aj e.1):
  cT W Z0<=
   (∑ key∈bc aj,
    ((ba aj key.1 key.2).card:ℝ)*
     b9 W key.1)*aK W:=by
 classical
 let I:=cl W Z0
 let blockBound:ℕ->aM->ℝ:=fun k _=>
  if k∈I then cw aj k else 0
 have hblockNonneg:∀ k b,0<=blockBound k b:=by
  intro k b
  dsimp [blockBound]
  split
  ·unfold cw
   positivity
  ·positivity
 have hcomponentBound:∀ e,e∈a1 W Z0->
   ∀ b∈aj.blocks e.1,
    aV (W.a2 e) (aj.blocks e.1) b<=
     blockBound e.1 b:=by
  intro e he b hb
  have hpair:e∈W.dB:=dn W Z0 he
  have hanchor:e.1∈W.bH:=by
   simpa [aa.gi] using hpair.1
  have hI:e.1∈I:=by
   change e.1∈cl W Z0
   rw [cl,Finset.mem_filter]
   exact ⟨hanchor,⟨e.2,he⟩⟩
  simpa [blockBound,hI] using hcomponentCap e he b hb
 have hmass:=gJ aj blockBound
  hblockNonneg (aj.nt) hcomponentBound
 have hanchorEq:=jx aj
 have hbandEq:=kz aj
 simpa [blockBound,I,hanchorEq,hbandEq] using hmass
def b7 {W:aa} {Z0:ℕ}
  (aj:a9 W Z0):ℝ:=
 32*(W.af.B+2)*
  (W.ar.eta.den:ℝ)*(aj.b4+4)
theorem jF
  {W:aa} {Z0:ℕ}
  (aj:a9 W Z0)
  (hentropy:∀ key∈bc aj,
   (aR key.1 key.2 W.af.B).Finite/\
    ((aR key.1 key.2 W.af.B).ncard:ℝ)*
     Nat.ceil (Real.logb 2 (4*key.1))<=Real.sqrt key.1)
  (hfibres:∀ key∈bc aj,
   ∀ σ∈aR key.1 key.2 W.af.B,
    (cx W.ar.eta.den aj.gap.bR
      W.af.B aj.b4 W Z0 aj.aw σ).Finite/\
     ((cx W.ar.eta.den aj.gap.bR
      W.af.B aj.b4 W Z0 aj.aw σ).ncard:ℝ)<=
      (W.ar.eta.den:ℝ)*(aj.b4+4)*
       W.m*W.X/key.1):
  (∑ key∈bc aj,
    ((ba aj key.1 key.2).card:ℝ)*
     b9 W key.1)<=
   b7 aj*W.m*W.X*
    ∑ key∈bc aj,1/Real.sqrt key.1:=by
 have hsum:(∑ key∈bc aj,
   ((ba aj key.1 key.2).card:ℝ)*
    b9 W key.1)<=
   ∑ key∈bc aj,
    b7 aj*W.m*W.X*
     (1/Real.sqrt key.1):=by
  apply Finset.sum_le_sum
  intro key hkey
  have hD:0< key.1:=by
   rcases Finset.mem_image.mp hkey with ⟨kb,hkb,hkeyEq⟩
   have hpos:=aj.iR kb.1
   have hDvalue:aj.ci kb.1=key.1:=
    congrArg Prod.fst hkeyEq
   rw [←hDvalue]
   exact hpos
  have hfixed:=l8 hD aj
   (hentropy key hkey).1 (hentropy key hkey).2 (hfibres key hkey)
  calc
   ((ba aj key.1 key.2).card:ℝ)*
     b9 W key.1<=
    32*(W.af.B+2)*
     ((W.ar.eta.den:ℝ)*(aj.b4+4)*W.m*W.X)/
      Real.sqrt key.1:=hfixed
   _=b7 aj*W.m*W.X*
     (1/Real.sqrt key.1):=by
    unfold b7
    ring
 calc
  (∑ key∈bc aj,
    ((ba aj key.1 key.2).card:ℝ)*
     b9 W key.1)<=
   ∑ key∈bc aj,
    b7 aj*W.m*W.X*
     (1/Real.sqrt key.1):=hsum
  _=b7 aj*W.m*W.X*
    ∑ key∈bc aj,1/Real.sqrt key.1:=by
   rw [Finset.mul_sum]
theorem lv
  {W:aa} {Z0 Zstar:ℕ} {cBand:ℝ}
  (aj:a9 W Z0)
  (hsignature:∀ D Z:ℕ,
   Zstar<=Z->cBand*(2:ℝ)^Z<=D->
    (aR D Z W.af.B).Finite/\
     ((aR D Z W.af.B).ncard:ℝ)*
      Nat.ceil (Real.logb 2 (4*D))<=Real.sqrt D)
  (hZ:∀ key∈bc aj,Zstar<=key.2)
  (hD:∀ key∈bc aj,
   cBand*(2:ℝ)^key.2<=key.1):
  ∀ key∈bc aj,
   (aR key.1 key.2 W.af.B).Finite/\
    ((aR key.1 key.2 W.af.B).ncard:ℝ)*
     Nat.ceil (Real.logb 2 (4*key.1))<=Real.sqrt key.1:=by
 intro key hkey
 have h:=hsignature key.1 key.2 (hZ key hkey) (hD key hkey)
 exact h
theorem iu
  {W:aa} {Z0:ℕ}
  (aj:a9 W Z0) (P:ℕ->ℕ->Prop)
  (hP:∀ e∈a1 W Z0,
   P (aj.ci e.1) (aj.gf e.1)):
  ∀ key∈bc aj,P key.1 key.2:=by
 classical
 intro key hkey
 rcases Finset.mem_image.mp hkey with ⟨kb,hsource,hkeyEq⟩
 have hsourceData:=(ek aj kb).mp hsource
 have hkInterior:=hsourceData.1
 rw [cl,Finset.mem_filter] at hkInterior
 rcases hkInterior.2 with ⟨T,he⟩
 have hp:=hP (kb.1,T) he
 have hD:aj.ci kb.1=key.1:=
  congrArg Prod.fst hkeyEq
 have hZ:aj.gf kb.1=key.2:=
  congrArg Prod.snd hkeyEq
 simpa [hD,hZ] using hp
def fW (key:ℕ × ℕ):ℕ:=Nat.log 2 key.1
theorem n2
  {W:aa} {Z0:ℕ}
  (aj:a9 W Z0)
  (key:ℕ × ℕ) (hkey:key∈bc aj):
  (∃ d:ℕ,key.1=2^d)/\(∃ z:ℕ,key.2=2^z):=by
 classical
 rcases Finset.mem_image.mp hkey with ⟨kb,hsource,hkeyEq⟩
 have hsourceData:=(ek aj kb).mp hsource
 have hkInterior:=hsourceData.1
 rw [cl,Finset.mem_filter] at hkInterior
 rcases hkInterior.2 with ⟨T,he⟩
 have hspatial:=aj.jZ (kb.1,T) he kb.2 hsourceData.2
 change ca W.ar.eta.den aj.gap.bR
  W.af.B aj.b4 W Z0 aj.aw
   (cG (aj.ci kb.1)
    (aj.gf kb.1) kb.2) kb at hspatial
 rcases hspatial with ⟨data,t,hrec,hparameter⟩
 have hcandidate:=hrec.2.2.2.2.2.2.1
 have hvalidEncoding:
   (cG (aj.ci kb.1)
    (aj.gf kb.1) kb.2).Valid:=hcandidate.1
 have hDpow:∃ d:ℕ,aj.ci kb.1=2^d:=by
  simpa [cG] using hvalidEncoding.1
 have hZpow:∃ z:ℕ,aj.gf kb.1=2^z:=by
  simpa [cG] using hvalidEncoding.2.1
 have hD:aj.ci kb.1=key.1:=
  congrArg Prod.fst hkeyEq
 have hZ:aj.gf kb.1=key.2:=
  congrArg Prod.snd hkeyEq
 simpa [hD,hZ] using And.intro hDpow hZpow
theorem iE
  {W:aa} {Z0:ℕ}
  (aj:a9 W Z0)
  (key:ℕ × ℕ) (hkey:key∈bc aj):
  key.1=2^fW key:=by
 rcases (n2 aj key hkey).1 with ⟨d,hd⟩
 have hlog:Nat.log 2 key.1=d:=by
  calc
   Nat.log 2 key.1=Nat.log 2 (2^d):=congrArg (Nat.log 2) hd
   _=d:=Nat.log_pow (by omega:1< 2) d
 calc
  key.1=2^d:=hd
  _=2^fW key:=by rw [fW,hlog]
theorem kh
  {Z0 Z:ℕ} (h:(Z0:ℝ)/32< Z):Z0/32<=Z:=by
 have hfloor:((Z0/32:ℕ):ℝ)<=(Z0:ℝ)/32:=
  Nat.cast_div_le
 exact_mod_cast (hfloor.trans h.le)
theorem jV
  {W:aa} {Z0:ℕ}
  (aj:a9 W Z0)
  (hsource:∀ aw:aW,
   cB W.ar.eta.den W Z0 aw->
    ∀ σ:bM,
     σ∈aR σ.D σ.Z W.af.B->
      0< σ.D->
       (cx W.ar.eta.den aj.gap.bR
         W.af.B aj.b4 W Z0 aw σ).Finite/\
        ((cx W.ar.eta.den aj.gap.bR
         W.af.B aj.b4 W Z0 aw σ).ncard:ℝ)<=
          (W.ar.eta.den:ℝ)*(aj.b4+4)*
           W.m*W.X/σ.D):
  ∀ key∈bc aj,
   ∀ σ∈aR key.1 key.2 W.af.B,
    (cx W.ar.eta.den aj.gap.bR
      W.af.B aj.b4 W Z0 aj.aw σ).Finite/\
     ((cx W.ar.eta.den aj.gap.bR
      W.af.B aj.b4 W Z0 aj.aw σ).ncard:ℝ)<=
       (W.ar.eta.den:ℝ)*(aj.b4+4)*
        W.m*W.X/key.1:=by
 intro key hkey σ hσ
 have hσD:σ.D=key.1:=hσ.2.1
 have hσZ:σ.Z=key.2:=hσ.2.2.1
 have hσOwn:σ∈aR σ.D σ.Z W.af.B:=by
  simpa [hσD,hσZ] using hσ
 have hDpos:0< σ.D:=by
  rw [hσD]
  rcases Finset.mem_image.mp hkey with ⟨kb,hkb,hkeyEq⟩
  have hkeyD:aj.ci kb.1=key.1:=
   congrArg Prod.fst hkeyEq
  rw [←hkeyD]
  exact aj.iR kb.1
 have h:=hsource aj.aw aj.mo σ hσOwn hDpos
 simpa [hσD] using h
theorem ln
  {W:aa} {Z0:ℕ}
  (aj:a9 W Z0)
  (hcomponentCap:∀ e,e∈a1 W Z0->
   ∀ b∈aj.blocks e.1,
    aV (W.a2 e) (aj.blocks e.1) b<=
     cw aj e.1)
  (hentropy:∀ key∈bc aj,
   (aR key.1 key.2 W.af.B).Finite/\
    ((aR key.1 key.2 W.af.B).ncard:ℝ)*
     Nat.ceil (Real.logb 2 (4*key.1))<=Real.sqrt key.1)
  (hfibres:∀ key∈bc aj,
   ∀ σ∈aR key.1 key.2 W.af.B,
    (cx W.ar.eta.den aj.gap.bR
      W.af.B aj.b4 W Z0 aj.aw σ).Finite/\
     ((cx W.ar.eta.den aj.gap.bR
      W.af.B aj.b4 W Z0 aj.aw σ).ncard:ℝ)<=
       (W.ar.eta.den:ℝ)*(aj.b4+4)*
        W.m*W.X/key.1)
  (tail:ℝ) (c9:
   (∑ key∈bc aj,1/Real.sqrt key.1)<=tail):
  cT W Z0<=
   b7 aj*tail*W.m*W.X*aK W:=by
 have hmass:=jR aj hcomponentCap
 have hbands:=jF aj hentropy hfibres
 have hconstantNonneg:0<=b7 aj:=by
  unfold b7
  have hB:0<=W.af.B+2:=by linarith [W.af.ot]
  have hstep:0<=aj.b4+4:=by linarith [aj.nC]
  positivity
 have hmXNonneg:0<=b7 aj*W.m*W.X:=by
  exact mul_nonneg
   (mul_nonneg hconstantNonneg (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
 have hbandTail:
   (∑ key∈bc aj,
    ((ba aj key.1 key.2).card:ℝ)*
     b9 W key.1)<=
    b7 aj*W.m*W.X*tail:=
  hbands.trans (mul_le_mul_of_nonneg_left c9 hmXNonneg)
 have hlength:0<=aK W:=by
  unfold aK
  exact mul_nonneg W.af.la.le (Nat.cast_nonneg _)
 calc
  cT W Z0<=
    (∑ key∈bc aj,
     ((ba aj key.1 key.2).card:ℝ)*
      b9 W key.1)*aK W:=hmass
  _<=(b7 aj*W.m*W.X*tail)*
    aK W:=mul_le_mul_of_nonneg_right hbandTail hlength
  _=b7 aj*tail*W.m*W.X*
    aK W:=by ring
def fk (Z0:ℕ):ℝ:=
 aF⁻¹*(1-aF)⁻¹*d7 Z0
theorem ll (Z0:ℕ):0<=fk Z0:=by
 unfold fk
 have houterInv:0<=aF⁻¹:=
  inv_nonneg.mpr d4
 have htailInv:0<=(1-aF)⁻¹:=
  inv_nonneg.mpr (sub_nonneg.mpr eL)
 exact mul_nonneg (mul_nonneg houterInv htailInv) (ms Z0)
theorem jN:
  Tendsto fk atTop (𝓝 0):=by
 let C:ℝ:=aF⁻¹*(1-aF)⁻¹
 have hconst:Tendsto (fun _:ℕ=> C) atTop (𝓝 C):=tendsto_const_nhds
 have h:=hconst.mul kR
 change Tendsto (fun Z0:ℕ=>
  aF⁻¹*(1-aF)⁻¹*
   d7 Z0) atTop (𝓝 0)
 simpa [C] using h
theorem mm (ad:br):
  ∃ Zmin:ℕ,∃ ηQ:ℕ->ℝ,(∀ Z0,0<=ηQ Z0)/\
   Tendsto ηQ atTop (𝓝 0)/\
   ∀ Z0:ℕ,Zmin<=Z0->
    ∀ F:db,F.cW ad->
     ∀ᶠ L:ℕ in atTop,
      ∃ _refinement:a9 (F.aG L) Z0,
       cT (F.aG L) Z0<=
        ηQ Z0*(F.aG L).m*(F.aG L).X*
         aK (F.aG L):=by
 obtain ⟨gap,b4,hCstep,Zcertificate,cBand,hcBand,hcertificate⟩:=
  f4 ad
 obtain ⟨Zstar,CB,hCB,hsignature⟩:=
  my ad.af.B cBand
   ad.af.ot hcBand
 obtain ⟨Ztail,c9⟩:=
  gw cBand hcBand
 obtain ⟨Zsource,hsource⟩:=
  nr ad gap b4 hCstep
 let Zband:=max Zstar Ztail
 let Zmin:=max Zcertificate (max Zsource (32*Zband))
 let Cmass:ℝ:=
  32*(ad.af.B+2)*(ad.Q:ℝ)*(b4+4)
 let ηQ:ℕ->ℝ:=fun Z0=> Cmass*fk Z0
 have hCmass:0<=Cmass:=by
  dsimp [Cmass]
  have hB:0<=ad.af.B+2:=by
   linarith [ad.af.ot]
  have hstep:0<=b4+4:=by linarith
  positivity
 have hηNonneg:∀ Z0,0<=ηQ Z0:=by
  intro Z0
  exact mul_nonneg hCmass (ll Z0)
 have hηTendsto:Tendsto ηQ atTop (𝓝 0):=by
  have hconst:Tendsto (fun _:ℕ=> Cmass) atTop (𝓝 Cmass):=
   tendsto_const_nhds
  simpa [ηQ] using hconst.mul jN
 refine ⟨Zmin,ηQ,hηNonneg,hηTendsto,?_⟩
 intro Z0 hZ0 F hF
 have hZcertificate:Zcertificate<=Z0:=
  (le_max_left Zcertificate (max Zsource (32*Zband))).trans hZ0
 have hZsource:Zsource<=Z0:=
  (le_trans (le_max_left Zsource (32*Zband))
   (le_max_right Zcertificate (max Zsource (32*Zband)))).trans hZ0
 have hZbandScale:32*Zband<=Z0:=
  (le_trans (le_max_right Zsource (32*Zband))
   (le_max_right Zcertificate (max Zsource (32*Zband)))).trans hZ0
 have hZbandBase:Zband<=Z0/32:=by
  exact (Nat.le_div_iff_mul_le (by omega:0< 32)).2
   (by simpa [Nat.mul_comm] using hZbandScale)
 filter_upwards [hcertificate Z0 hZcertificate F hF,
   hsource Z0 hZsource F hF] with L hcertificateL hsourceL
 rcases hcertificateL with ⟨aj,hfacts⟩
 refine ⟨aj,?_⟩
 let W:=F.aG L
 have hstructural:W.af=ad.af:=by
  dsimp [W]
  rw [F.d9,hF.2.1]
 have hdenominator:W.ar.eta.den=ad.Q:=by
  dsimp [W]
  rw [F.g6]
  exact hF.1
 have hcomponentCap:∀ e,e∈a1 W Z0->
   ∀ b∈aj.blocks e.1,
    aV (W.a2 e) (aj.blocks e.1) b<=
     cw aj e.1:=by
  intro e he b hb
  simpa [cw] using hfacts.mr e he b hb
 have hmeanKey:∀ key∈bc aj,
   (Z0:ℝ)/32< key.2:=
  iu aj
   (fun _ Z=> (Z0:ℝ)/32< Z)
   (by
    intro e he
    exact hfacts.mK e he)
 have hdenKey:∀ key∈bc aj,
   cBand*(2:ℝ)^key.2<=key.1:=
  iu aj
   (fun D Z=> cBand*(2:ℝ)^Z<=D)
   (by
    intro e he
    exact hfacts.lD e he)
 have hcutoffKey:∀ key∈bc aj,
   Z0/32<=key.2:=by
  intro key hkey
  exact kh (hmeanKey key hkey)
 have hZstarKey:∀ key∈bc aj,
   Zstar<=key.2:=by
  intro key hkey
  exact (le_max_left Zstar Ztail).trans
   (hZbandBase.trans (hcutoffKey key hkey))
 have hZtailKey:∀ key∈bc aj,
   Ztail<=key.2:=by
  intro key hkey
  exact (le_max_right Zstar Ztail).trans
   (hZbandBase.trans (hcutoffKey key hkey))
 have hsignatureW:∀ D Z:ℕ,
   Zstar<=Z->cBand*(2:ℝ)^Z<=D->
    (aR D Z W.af.B).Finite/\
     ((aR D Z W.af.B).ncard:ℝ)*
      Nat.ceil (Real.logb 2 (4*D))<=Real.sqrt D:=by
  intro D Z hZ hD
  have h:=hsignature D Z hZ hD
  rw [hstructural]
  exact ⟨h.1,h.2.2⟩
 have hentropy:=lv aj hsignatureW
  hZstarKey hdenKey
 have hsourceForRefinement:
   ∀ aw:aW,
    cB W.ar.eta.den W Z0 aw->
     ∀ σ:bM,
      σ∈aR σ.D σ.Z W.af.B->
       0< σ.D->
        (cx W.ar.eta.den aj.gap.bR
          W.af.B aj.b4 W Z0 aw σ).Finite/\
         ((cx W.ar.eta.den aj.gap.bR
          W.af.B aj.b4 W Z0 aw σ).ncard:ℝ)<=
           (W.ar.eta.den:ℝ)*(aj.b4+4)*
            W.m*W.X/σ.D:=by
  intro aw hselection σ hσ hσD
  have hselectionContext:
    cB ad.Q W Z0 aw:=by
   simpa [hdenominator] using hselection
  have hσContext:
    σ∈aR σ.D σ.Z ad.af.B:=by
   simpa [hstructural] using hσ
  have h:=hsourceL aw hselectionContext σ hσContext hσD
  simpa [hdenominator,hstructural,hfacts.nF,
   hfacts.nT] using h
 have hfibres:=jV aj
  hsourceForRefinement
 have hdyadic:∀ key∈bc aj,
   key.1=2^fW key:=
  iE aj
 have htailBound:
   (∑ key∈bc aj,1/Real.sqrt key.1)<=
    fk Z0:=by
  exact c9 (bc aj) fW Z0
   hdyadic hcutoffKey hZtailKey hdenKey
 have hmass:=ln aj hcomponentCap
  hentropy hfibres (fk Z0) htailBound
 have hconstant:b7 aj=Cmass:=by
  unfold b7
  dsimp [Cmass]
  rw [hfacts.nT,hstructural,hdenominator]
 simpa [W,hconstant,ηQ] using hmass
end Erdos260
noncomputable section
open Filter MeasureTheory Set Topology Asymptotics
open scoped BigOperators ENNReal List
namespace Erdos260
def aB (μ:ℝ):ℝ:=
 if μ< 0 then-μ else if 1< μ then μ-1 else 0
inductive kI
 | dG
 | direct
 | boundaryZero
 | boundaryOne
 deriving DecidableEq,Repr
instance:Fintype kI:=
 {elems:={kI.dG,kI.direct,kI.boundaryZero,
   kI.boundaryOne},
  complete:=by intro x;cases x<;> simp}
structure ap where
 fe:ℕ
 tag:kI
 fE:ℕ
 fO:ℕ
 deriving DecidableEq,Repr
namespace ap
theorem ext {a b:ap} (h1:a.fe=b.fe)
  (h2:a.tag=b.tag) (h3:a.fE=b.fE)
  (h4:a.fO=b.fO):a=b:=by
 cases a
 cases b
 simp_all
def dG:ap:=⟨0,.dG,0,0⟩
def ei:bJ->kI
 | .interior=> .direct
 | .boundaryZero=> .boundaryZero
 | .boundaryOne=> .boundaryOne
 | .exterior=> .direct
def bm (Q:ℕ) (base:ac) (aJ:al):
  ap:=
 if _h:aJ=[] then dG else
  {fe:=
    ((List.range aJ.length).filter fun r=>
     ao
      ((base.ah Q (aJ.take r)).aL Q)=.interior).length
   tag:=ei
    (ao
     ((base.ah Q aJ.dropLast).aL Q))
   fE:=
    ((List.range aJ.length).filter fun r=>
     ao
      ((base.ah Q (aJ.take r)).aL Q)=
       .boundaryOne).length
   fO:=aJ.getLastD 0}
@[simp] theorem ofFirstExit_nil (Q:ℕ) (base:ac):
  bm Q base []=dG:=by
 simp [bm]
def Valid (m L bR:ℕ) (da:ap):Prop:=
 da.fe<=m/\da.fE<=m/\
  (da.tag=.dG->da=dG)/\
  (da.tag≠.dG->
   1<=da.fO/\da.fO<=L+bR+1)/\
  (da.tag=.boundaryOne->2<=da.fO)
def gX (W:aa) (Z0:ℕ) (e:az)
  (da:ap) (line:ac)
  (aY:al):Prop:=
 ∃ base cE:ac,∃ aJ fj:al,
  cD W Z0 (ak W e.1) base/\
   aE W e.1=aJ++aY++fj/\
   aZ W.ar.eta.den base aJ line/\
   aZ W.ar.eta.den line aY cE/\
   ao (line.aL W.ar.eta.den)=.exterior/\
   (∀ r< aJ.length,∃ state:ac,
    aZ W.ar.eta.den base (aJ.take r) state/\
     ao (state.aL W.ar.eta.den)≠.exterior)/\
   da=bm W.ar.eta.den base aJ
end ap
def b1 (Q X:ℕ) (x r:ℤ):Prop:=
 -(X:ℤ)<=x/\x<=3*X/\0<=r/\r<=(Q:ℤ)*(x+2)
def bI (Q X:ℕ) (line:ac)
  (aU:al):Set ℤ:=
 {t |
  b1 Q X
   (line.A+line.H*t) (line.C+line.K*t)/\
  let cE:=line.ah Q aU
  b1 Q X
   (cE.A+cE.H*t) (cE.C+cE.K*t)}
def bd (p:fV):ℝ:=
 (p.af.d1+1)*
  au (p.cd/(p.af.d1+1))
theorem nG (μ:ℝ) (g:ℕ) (hg:1<=g)
  (hμ:μ∉Set.Icc (0:ℝ) 1):
  (2:ℝ)^g*aB μ<=
   aB ((2:ℝ)^g*μ-1):=by
 have hpow0:0< (2:ℝ)^g:=pow_pos (by norm_num) _
 have hpow2:(2:ℝ)<=(2:ℝ)^g:=by
  simpa using (pow_le_pow_right₀ (by norm_num:(1:ℝ)<=2) hg)
 by_cases hneg:μ< 0
 ·have hnext:(2:ℝ)^g*μ-1< 0:=by
   nlinarith [mul_neg_of_pos_of_neg hpow0 hneg]
  rw [aB,if_pos hneg]
  rw [aB,if_pos hnext]
  linarith
 ·have hnonneg:0<=μ:=le_of_not_gt hneg
  have hgt:1< μ:=by
   by_contra hnot
   exact hμ ⟨hnonneg,le_of_not_gt hnot⟩
  have hnext:1< (2:ℝ)^g*μ-1:=by
   nlinarith [mul_le_mul_of_nonneg_right hpow2 hnonneg]
  rw [aB,if_neg hneg,if_pos hgt]
  rw [aB,if_neg (not_lt_of_ge (le_trans (by norm_num) hnext.le)),
   if_pos hnext]
  nlinarith
theorem fg (μ:ℚ)
  (h:ao μ=.exterior):
  (μ:ℝ)∉Set.Icc (0:ℝ) 1:=by
 intro hmem
 have hmemQ:μ∈Set.Icc (0:ℚ) 1:=by
  exact ⟨by exact_mod_cast hmem.1,by exact_mod_cast hmem.2⟩
 rcases hmemQ with ⟨hμ0,hμ1⟩
 unfold ao at h
 by_cases h0:μ=0
 ·simp [h0] at h
 by_cases h1:μ=1
 ·simp [h1] at h
 have cp:0< μ/\μ< 1:=
  ⟨lt_of_le_of_ne hμ0 (Ne.symm h0),lt_of_le_of_ne hμ1 h1⟩
 simp [h0,h1,cp] at h
theorem ap.k4 (Q:ℕ) (hQ:0< Q)
  (left right:ac) (aJ:al)
  (hslope:left.aL Q=right.aL Q):
  ap.bm Q left aJ=
   ap.bm Q right aJ:=by
 by_cases hnil:aJ=[]
 ·subst aJ
  simp [ap.bm]
 ·rw [ap.bm,dif_neg hnil,
   ap.bm,dif_neg hnil]
  have hstate (r:ℕ):
    ao ((left.ah Q (aJ.take r)).aL Q)=
     ao ((right.ah Q (aJ.take r)).aL Q):=
   congrArg ao
    (ac.cC Q hQ left right
     (aJ.take r) hslope)
  have hlast:
    ao ((left.ah Q aJ.dropLast).aL Q)=
     ao ((right.ah Q aJ.dropLast).aL Q):=
   congrArg ao
    (ac.cC Q hQ left right
     aJ.dropLast hslope)
  simp_rw [hstate]
  rw [hlast]
theorem cU (Q:ℕ)
  (line cE:ac) (aU:al):
  aZ Q line aU cE↔
   cE=line.ah Q aU:=by
 constructor
 ·intro h
  induction h with
  | nil=> rfl
  | cons line next cE g gs hnext c9 ih=>
    subst next
    simpa only [ac.ah] using ih
 ·intro h
  subst cE
  induction aU generalizing line with
  | nil=> exact aZ.nil line
  | cons g gs ih=>
    exact aZ.cons line (line.ay Q g)
     ((line.ay Q g).ah Q gs) g gs rfl
     (ih (line.ay Q g))
private def cg (Q:ℕ) (base:ac)
  (aU:al) (region:bJ):ℕ:=
 (List.range aU.length).countP fun r=>
  ao ((base.ah Q (aU.take r)).aL Q)=region
private theorem mU {α:Type*} (l:List α)
  (p q:α->Bool) (h:∀ x∈l,p x=q x):
  l.countP p=l.countP q:=by
 induction l with
 | nil=> rfl
 | cons a l ih=>
   rw [List.countP_cons,List.countP_cons,h a (by simp)]
   exact congrArg (fun n=> n+if q a=true then 1 else 0)
    (ih fun x hx=> h x (by simp [hx]))
@[simp] private theorem cH (Q g:ℕ)
  (base:ac) (aU:al) (region:bJ):
  cg Q base (g::aU) region=
   (if ao (base.aL Q)=region then 1 else 0)+
    cg Q (base.ay Q g) aU region:=by
 unfold cg
 rw [List.length_cons,List.range_succ_eq_map,List.countP_cons,
  List.countP_map]
 have c9:=mU (List.range aU.length)
  ((fun r=> decide
   (ao
    ((base.ah Q ((g::aU).take r)).aL Q)=region)) ∘
   Nat.succ)
  (fun r=> decide
   (ao
    (((base.ay Q g).ah Q (aU.take r)).aL Q)=
     region))
  (by
   intro r hr
   simp only [Function.comp_apply,List.take_succ_cons,
    ac.ah])
 rw [c9]
 simp only [List.take_zero,ac.ah,decide_eq_true_eq]
 omega
private def cj (Q:ℕ) (base:ac)
  (aU:al):Prop:=
 aU.cb/\
  (∀ r< aU.length,
   ao ((base.ah Q (aU.take r)).aL Q)≠
    .exterior)/\
  ao ((base.ah Q aU).aL Q)=.exterior
private theorem eW (μ:ℚ):
  ao μ=.interior↔0< μ/\μ< 1:=by
 unfold ao
 by_cases h0:μ=0
 ·simp [h0]
 by_cases h1:μ=1
 ·simp [h1]
 simp [h0,h1]
private theorem el (μ:ℚ):
  ao μ=.boundaryZero↔μ=0:=by
 constructor
 ·intro h
  by_contra h0
  unfold ao at h
  rw [if_neg h0] at h
  by_cases h1:μ=1
  ·rw [if_pos h1] at h
   contradiction
  ·rw [if_neg h1] at h
   by_cases hi:0< μ/\μ< 1
   ·rw [if_pos hi] at h
    contradiction
   ·rw [if_neg hi] at h
    contradiction
 ·rintro rfl
  simp [ao]
private theorem ew (μ:ℚ):
  ao μ=.boundaryOne↔μ=1:=by
 constructor
 ·intro h
  by_contra h1
  unfold ao at h
  by_cases h0:μ=0
  ·simp [h0] at h
  simp only [h0,h1,if_false] at h
  split at h<;> contradiction
 ·rintro rfl
  simp [ao]
private theorem kl (μ:ℚ):
  ao μ≠.exterior↔0<=μ/\μ<=1:=by
 constructor
 ·intro h
  cases hregion:ao μ with
  | interior=>
    have hi:=(eW μ).mp hregion
    exact ⟨hi.1.le,hi.2.le⟩
  | boundaryZero=>
    rw [(el μ).mp hregion]
    norm_num
  | boundaryOne=>
    rw [(ew μ).mp hregion]
    norm_num
  | exterior=> exact (h hregion).elim
 ·rintro ⟨h0,h1⟩ hext
  apply fg μ hext
  exact ⟨by exact_mod_cast h0,by exact_mod_cast h1⟩
private theorem cj.tail {Q g:ℕ} {base:ac}
  {aU:al} (h:cj Q base (g::aU)):
  cj Q (base.ay Q g) aU:=by
 refine ⟨?_,?_,?_⟩
 ·intro x hx
  exact h.1 x (by simp [hx])
 ·intro r hr
  have hproper:=h.2.1 (r+1) (by simp;omega)
  simpa only [List.take_succ_cons,ac.ah] using hproper
 ·simpa only [ac.ah] using h.2.2
private theorem cj.iQ {Q:ℕ}
  {base:ac} {aU:al} (dd:aU≠[])
  (h:cj Q base aU):
  ao (base.aL Q)≠.exterior:=by
 have hlen:0< aU.length:=List.length_pos_iff.mpr dd
 simpa only [List.take_zero,ac.ah] using h.2.1 0 hlen
private theorem cj.jf {Q g:ℕ}
  {base:ac} {aU:al}
  (h:cj Q base (g::aU)):1<=g:=by
 exact h.1 g (by simp)
private theorem jL (Q g:ℕ) (hQ:0< Q)
  (base:ac)
  (hbase:ao (base.aL Q)=.boundaryZero):
  ao ((base.ay Q g).aL Q)=.exterior:=by
 have hslope:base.aL Q=0:=
  (el _).mp hbase
 rw [ac.bE Q hQ,hslope]
 norm_num [ao]
private theorem eq (Q g:ℕ)
  (hQ:0< Q) (base:ac) (hg:1<=g)
  (hbase:ao (base.aL Q)=.boundaryOne)
  (hnext:ao ((base.ay Q g).aL Q)≠.exterior):
  g=1/\
   ao ((base.ay Q g).aL Q)=.boundaryOne:=by
 have hslope:base.aL Q=1:=
  (ew _).mp hbase
 have hbounds:=(kl _).mp hnext
 have hformula:=ac.bE Q hQ base g
 have hg_one:g=1:=by
  by_contra hne
  have hg_two:2<=g:=by omega
  have hpow:(2:ℚ)^2<=(2:ℚ)^g:=
   pow_le_pow_right₀ (by norm_num) hg_two
  rw [hslope] at hformula
  norm_num at hformula
  nlinarith
 subst g
 refine ⟨rfl,?_⟩
 rw [ac.bE Q hQ,hslope]
 norm_num [ao]
private theorem dZ (Q:ℕ) (hQ:0< Q)
  (base:ac) (aU:al)
  (hbase:ao (base.aL Q)=.boundaryZero)
  (dd:cj Q base aU):
  ∃ g:ℕ,aU=[g]:=by
 cases aU with
 | nil=>
   have:=dd.2.2
   simp only [ac.ah] at this
   rw [hbase] at this
   contradiction
 | cons g gs=>
   refine ⟨g,?_⟩
   by_contra hne
   have hgs:gs≠[]:=by
    intro hnil
    subst gs
    exact hne rfl
   have hproper:
     ao ((base.ay Q g).aL Q)≠.exterior:=by
    have hlt:1< (g::gs).length:=by
     simp only [List.length_cons]
     exact Nat.succ_lt_succ (List.length_pos_iff.mpr hgs)
    simpa only [List.take_succ_cons,List.take_zero,
     ac.ah] using dd.2.1 1 hlt
   exact hproper (jL Q g hQ base hbase)
private theorem ga (Q:ℕ) (hQ:0< Q):
  ∀ (base:ac) (aU:al),
   ao (base.aL Q)=.boundaryOne->
   cj Q base aU->
   ∀ r< aU.length,
    ao ((base.ah Q (aU.take r)).aL Q)=
     .boundaryOne:=by
 intro base aU
 induction aU generalizing base with
 | nil=> simp
 | cons g gs ih=>
   intro hbase dd r hr
   cases r with
   | zero=> simpa only [List.take_zero,ac.ah] using hbase
   | succ r=>
     have hrTail:r< gs.length:=by simpa using hr
     have hgs:gs≠[]:=List.ne_nil_of_length_pos (lt_of_le_of_lt
      (Nat.zero_le r) hrTail)
     have hnextNonexterior:
       ao ((base.ay Q g).aL Q)≠.exterior:=by
      have hlt:1< (g::gs).length:=by
       simp only [List.length_cons]
       exact Nat.succ_lt_succ (List.length_pos_iff.mpr hgs)
      simpa only [List.take_succ_cons,List.take_zero,
       ac.ah] using dd.2.1 1 hlt
     have hnext:=eq Q g hQ base
      dd.jf hbase hnextNonexterior
     simpa only [List.take_succ_cons,ac.ah] using
      ih (base.ay Q g) hnext.2 dd.tail r hrTail
private theorem f2 (Q:ℕ) (hQ:0< Q)
  (base:ac) (g:ℕ) (tail:al)
  (c9:tail≠[])
  (hbase:ao (base.aL Q)=.boundaryOne)
  (dd:cj Q base (g::tail)):g=1:=by
 have hnextNonexterior:
   ao ((base.ay Q g).aL Q)≠.exterior:=by
  have hlt:1< (g::tail).length:=by
   simp only [List.length_cons]
   exact Nat.succ_lt_succ (List.length_pos_iff.mpr c9)
  simpa only [List.take_succ_cons,List.take_zero,
   ac.ah] using dd.2.1 1 hlt
 exact (eq Q g hQ base
  dd.jf hbase hnextNonexterior).1
private theorem er
  (Q:ℕ) (hQ:0< Q) (base:ac) (aU:al)
  (hbase:ao (base.aL Q)=.boundaryZero\/
   ao (base.aL Q)=.boundaryOne)
  (dd:cj Q base aU):
  cg Q base aU .interior=0:=by
 have hall:∀ r< aU.length,
   ao ((base.ah Q (aU.take r)).aL Q)≠
    .interior:=by
  rcases hbase with hzero | hone
  ·obtain ⟨g,rfl⟩:=
    dZ Q hQ base aU hzero dd
   intro r hr
   have hr0:r=0:=by simp at hr;omega
   subst r
   simp only [List.take_zero,ac.ah]
   rw [hzero]
   decide
  ·intro r hr
   rw [ga Q hQ base aU hone dd r hr]
   decide
 rw [cg,List.countP_eq_zero]
 intro r hr
 have hrlt:r< aU.length:=List.mem_range.mp hr
 simp only [decide_eq_true_eq]
 exact hall r hrlt
private theorem em (Q:ℕ) (hQ:0< Q)
  (base:ac) (aU:al) (hwordNonempty:aU≠[])
  (dd:cj Q base aU):
  (ao (base.aL Q)=.boundaryZero->
    (ap.bm Q base aU).tag=.boundaryZero)/\
   (ao (base.aL Q)=.boundaryOne->
    (ap.bm Q base aU).tag=.boundaryOne):=by
 constructor
 ·intro hzero
  obtain ⟨g,rfl⟩:=
   dZ Q hQ base aU hzero dd
  rw [ap.bm,dif_neg (by simp)]
  change ap.ei
   (ao ((base.ah Q [g].dropLast).aL Q))=
    .boundaryZero
  simp only [List.dropLast,ac.ah]
  rw [hzero]
  rfl
 ·intro hone
  have hlastIndex:aU.length-1< aU.length:=by
   exact Nat.sub_lt (List.length_pos_iff.mpr hwordNonempty) (by omega)
  have hlast:=ga Q hQ base aU hone dd
   (aU.length-1) hlastIndex
  have hdrop:ao
    ((base.ah Q aU.dropLast).aL Q)=.boundaryOne:=by
   simpa only [List.dropLast_eq_take] using hlast
  simp [ap.bm,hwordNonempty,
   ap.ei,hdrop]
private theorem ap.dh (Q:ℕ)
  (base:ac) (aU:al) (dd:aU≠[]):
  (ap.bm Q base aU).fe=
   cg Q base aU .interior:=by
 rw [ap.bm,dif_neg dd]
 change (List.filter _ (List.range aU.length)).length=_
 rw [←List.countP_eq_length_filter]
 rfl
private theorem ap.dY (Q:ℕ)
  (base:ac) (aU:al) (dd:aU≠[]):
  (ap.bm Q base aU).fE=
   cg Q base aU .boundaryOne:=by
 rw [ap.bm,dif_neg dd]
 change (List.filter _ (List.range aU.length)).length=_
 rw [←List.countP_eq_length_filter]
 rfl
private theorem ap.dR (Q g:ℕ)
  (base:ac) (tail:al) (c9:tail≠[]):
  (ap.bm Q base (g::tail)).tag=
   (ap.bm Q (base.ay Q g) tail).tag:=by
 cases tail with
 | nil=> exact (c9 rfl).elim
 | cons x xs=>
   simp [ap.bm,ac.ah]
private theorem ap.iZ (Q g:ℕ)
  (base:ac) (tail:al) (c9:tail≠[]):
  (ap.bm Q base (g::tail)).fO=
   (ap.bm Q (base.ay Q g) tail).fO:=by
 cases tail with
 | nil=> exact (c9 rfl).elim
 | cons x xs=> simp [ap.bm]
private theorem ap.lk (Q g:ℕ)
  (base:ac) (left right:al)
  (hleft:left≠[]) (hright:right≠[])
  (dE:ap.bm Q base (g::left)=
   ap.bm Q base (g::right)):
  ap.bm Q (base.ay Q g) left=
   ap.bm Q (base.ay Q g) right:=by
 apply ap.ext
 ·have hfield:=congrArg ap.fe dE
  rw [ap.dh Q base _ (by simp),
   ap.dh Q base _ (by simp),
   cH,cH] at hfield
  rw [ap.dh Q (base.ay Q g) left
   hleft,ap.dh Q (base.ay Q g)
   right hright]
  omega
 ·simpa only [ap.dR Q g base left hleft,
   ap.dR Q g base right hright] using
   congrArg ap.tag dE
 ·have hfield:=congrArg ap.fE dE
  rw [ap.dY Q base _ (by simp),
   ap.dY Q base _ (by simp),
   cH,cH] at hfield
  rw [ap.dY Q (base.ay Q g) left
   hleft,ap.dY Q (base.ay Q g)
   right hright]
  omega
 ·simpa only [ap.iZ Q g base left hleft,
   ap.iZ Q g base right hright] using
   congrArg ap.fO dE
private theorem gM
  (Q:ℕ) (hQ:0< Q) (base:ac) (g h:ℕ)
  (hg:1<=g) (hh:1<=h)
  (hbase:ao (base.aL Q)=.interior)
  (region:bJ) (hregion:region≠.exterior)
  (hgRegion:ao ((base.ay Q g).aL Q)=region)
  (hhRegion:ao ((base.ay Q h).aL Q)=region):
  g=h:=by
 have hbaseIrat:=(eW _).mp hbase
 have hbaseIreal:(base.aL Q:ℝ)∈Set.Ioo (0:ℝ) 1:=by
  exact ⟨by exact_mod_cast hbaseIrat.1,by exact_mod_cast hbaseIrat.2⟩
 cases region with
 | interior=>
   apply lB (base.aL Q:ℝ) hbaseIreal
   ·refine ⟨hg,?_⟩
    have hnextRat:=(eW _).mp hgRegion
    have hnextReal:
      (((base.ay Q g).aL Q:ℚ):ℝ)∈Set.Ioo 0 1:=by
     exact ⟨by exact_mod_cast hnextRat.1,
      by exact_mod_cast hnextRat.2⟩
    simpa only [ac.iw Q g hQ base] using hnextReal
   ·refine ⟨hh,?_⟩
    have hnextRat:=(eW _).mp hhRegion
    have hnextReal:
      (((base.ay Q h).aL Q:ℚ):ℝ)∈Set.Ioo 0 1:=by
     exact ⟨by exact_mod_cast hnextRat.1,
      by exact_mod_cast hnextRat.2⟩
    simpa only [ac.iw Q h hQ base] using hnextReal
 | boundaryZero=>
   have hgSlope:(base.ay Q g).aL Q=0:=
    (el _).mp hgRegion
   have hhSlope:(base.ay Q h).aL Q=0:=
    (el _).mp hhRegion
   have hgFormula:=ac.bE Q hQ base g
   have hhFormula:=ac.bE Q hQ base h
   have hpows:(2:ℚ)^g=(2:ℚ)^h:=by
    nlinarith [hbaseIrat.1]
   have hpowsNat:(2:ℕ)^g=2^h:=by exact_mod_cast hpows
   exact Nat.pow_right_injective (by norm_num) hpowsNat
 | boundaryOne=>
   have hgSlope:(base.ay Q g).aL Q=1:=
    (ew _).mp hgRegion
   have hhSlope:(base.ay Q h).aL Q=1:=
    (ew _).mp hhRegion
   have hgFormula:=ac.bE Q hQ base g
   have hhFormula:=ac.bE Q hQ base h
   have hpows:(2:ℚ)^g=(2:ℚ)^h:=by
    nlinarith [hbaseIrat.1]
   have hpowsNat:(2:ℕ)^g=2^h:=by exact_mod_cast hpows
   exact Nat.pow_right_injective (by norm_num) hpowsNat
 | exterior=> exact (hregion rfl).elim
private theorem dq (Q:ℕ)
  (base:ac) (aU:al) (region:bJ)
  (dd:aU≠[]) (hbase:ao (base.aL Q)=region):
  0< cg Q base aU region:=by
 cases aU with
 | nil=> exact (dd rfl).elim
 | cons g tail=>
   rw [cH,hbase]
   simp
private theorem ap.iH (Q g:ℕ)
  (base:ac):
  (ap.bm Q base [g]).tag=
   ap.ei (ao (base.aL Q)):=by
 rw [ap.bm,dif_neg (by simp)]
 rfl
private theorem cj.gL {Q g:ℕ}
  {base:ac} {tail:al} (c9:tail≠[])
  (dd:cj Q base (g::tail)):
  ao ((base.ay Q g).aL Q)≠.exterior:=by
 have hlt:1< (g::tail).length:=by
  simp only [List.length_cons]
  exact Nat.succ_lt_succ (List.length_pos_iff.mpr c9)
 simpa only [List.take_succ_cons,List.take_zero,
  ac.ah] using dd.2.1 1 hlt
private theorem fN (Q:ℕ) (hQ:0< Q)
  (base:ac) (g h:ℕ) (tail:al) (c9:tail≠[])
  (hsingle:cj Q base [g])
  (hlong:cj Q base (h::tail)):
  ap.bm Q base [g]≠
   ap.bm Q base (h::tail):=by
 intro dE
 have hbaseNon:=hsingle.iQ (by simp)
 cases hbaseRegion:ao (base.aL Q) with
 | exterior=> exact hbaseNon hbaseRegion
 | boundaryZero=>
   obtain ⟨x,hshape⟩:=dZ Q hQ base
    (h::tail) hbaseRegion hlong
   have:tail=[]:=by simpa using congrArg List.tail hshape
   exact c9 this
 | boundaryOne=>
   have hnext:=eq Q h hQ base
    hlong.jf hbaseRegion (hlong.gL c9)
   have hleftCount:
     (ap.bm Q base [g]).fE=1:=by
    rw [ap.dY Q base [g] (by simp),
     cH,hbaseRegion]
    simp [cg]
   have htailPositive:0< cg Q (base.ay Q h)
     tail .boundaryOne:=
    dq Q (base.ay Q h) tail
     .boundaryOne c9 hnext.2
   have hrightCount:2<=
     (ap.bm Q base (h::tail)).fE:=by
    rw [ap.dY Q base (h::tail)
     (by simp),cH,hbaseRegion]
    simpa [Nat.add_comm] using Nat.succ_le_succ htailPositive
   have hfield:=congrArg ap.fE dE
   omega
 | interior=>
   have hnextNon:=hlong.gL c9
   cases hnextRegion:ao ((base.ay Q h).aL Q) with
   | exterior=> exact hnextNon hnextRegion
   | interior=>
     have hleftCount:
       (ap.bm Q base [g]).fe=1:=by
      rw [ap.dh Q base [g] (by simp),
       cH,hbaseRegion]
      simp [cg]
     have htailPositive:0< cg Q (base.ay Q h)
       tail .interior:=
      dq Q (base.ay Q h) tail
       .interior c9 hnextRegion
     have hrightCount:2<=
       (ap.bm Q base (h::tail)).fe:=by
      rw [ap.dh Q base (h::tail)
       (by simp),cH,hbaseRegion]
      simpa [Nat.add_comm] using Nat.succ_le_succ htailPositive
     have hfield:=congrArg ap.fe dE
     omega
   | boundaryZero=>
     have hleftTag:(ap.bm Q base [g]).tag=
       .direct:=by
      rw [ap.iH,hbaseRegion]
      rfl
     have htailTag:=(em Q hQ (base.ay Q h)
      tail c9 hlong.tail).1 hnextRegion
     have hrightTag:
       (ap.bm Q base (h::tail)).tag=
        .boundaryZero:=by
      rw [ap.dR Q h base tail c9]
      exact htailTag
     have hfield:=congrArg ap.tag dE
     rw [hleftTag,hrightTag] at hfield
     contradiction
   | boundaryOne=>
     have hleftTag:(ap.bm Q base [g]).tag=
       .direct:=by
      rw [ap.iH,hbaseRegion]
      rfl
     have htailTag:=(em Q hQ (base.ay Q h)
      tail c9 hlong.tail).2 hnextRegion
     have hrightTag:
       (ap.bm Q base (h::tail)).tag=
        .boundaryOne:=by
      rw [ap.dR Q h base tail c9]
      exact htailTag
     have hfield:=congrArg ap.tag dE
     rw [hleftTag,hrightTag] at hfield
     contradiction
private theorem iA
  (Q:ℕ) (hQ:0< Q) (base:ac) (g h:ℕ)
  (left right:al) (hleft:left≠[]) (hright:right≠[])
  (hbase:ao (base.aL Q)=.interior)
  (hleftWord:cj Q base (g::left))
  (hrightWord:cj Q base (h::right))
  (dE:ap.bm Q base (g::left)=
   ap.bm Q base (h::right)):
  ao ((base.ay Q g).aL Q)=
   ao ((base.ay Q h).aL Q):=by
 let leftRegion:=ao ((base.ay Q g).aL Q)
 let rightRegion:=ao ((base.ay Q h).aL Q)
 have hleftNon:leftRegion≠.exterior:=hleftWord.gL hleft
 have hrightNon:rightRegion≠.exterior:=hrightWord.gL hright
 have hcounts:
   cg Q (base.ay Q g) left .interior=
    cg Q (base.ay Q h) right .interior:=by
  have hfield:=congrArg ap.fe dE
  rw [ap.dh Q base (g::left)
    (by simp),
   ap.dh Q base (h::right)
    (by simp),
   cH,cH,hbase] at hfield
  omega
 by_cases hleftInterior:leftRegion=.interior
 ·have hleftPos:0<
    cg Q (base.ay Q g) left .interior:=
   dq Q (base.ay Q g) left
    .interior hleft hleftInterior
  by_contra hne
  have hrightBoundary:rightRegion=.boundaryZero\/
    rightRegion=.boundaryOne:=by
   cases hrightRegion:rightRegion with
   | interior=> exact (hne (hleftInterior.trans hrightRegion.symm)).elim
   | boundaryZero=> exact Or.inl rfl
   | boundaryOne=> exact Or.inr rfl
   | exterior=> exact (hrightNon hrightRegion).elim
  have hrightZero:
    cg Q (base.ay Q h) right .interior=0:=
   er Q hQ
    (base.ay Q h) right hrightBoundary hrightWord.tail
  omega
 ·have hleftBoundary:leftRegion=.boundaryZero\/
    leftRegion=.boundaryOne:=by
   cases hleftRegion:leftRegion with
   | interior=> exact (hleftInterior hleftRegion).elim
   | boundaryZero=> exact Or.inl rfl
   | boundaryOne=> exact Or.inr rfl
   | exterior=> exact (hleftNon hleftRegion).elim
  by_cases hrightInterior:rightRegion=.interior
  ·have hrightPos:0<
     cg Q (base.ay Q h) right .interior:=
    dq Q (base.ay Q h) right
     .interior hright hrightInterior
   have hleftZero:
     cg Q (base.ay Q g) left .interior=0:=
    er Q hQ
     (base.ay Q g) left hleftBoundary hleftWord.tail
   omega
  ·have hrightBoundary:rightRegion=.boundaryZero\/
     rightRegion=.boundaryOne:=by
    cases hrightRegion:rightRegion with
    | interior=> exact (hrightInterior hrightRegion).elim
    | boundaryZero=> exact Or.inl rfl
    | boundaryOne=> exact Or.inr rfl
    | exterior=> exact (hrightNon hrightRegion).elim
   rcases hleftBoundary with hleftZero | hleftOne
   ·rcases hrightBoundary with hrightZero | hrightOne
    ·exact hleftZero.trans hrightZero.symm
    ·have hleftTag:=(em Q hQ
      (base.ay Q g) left hleft hleftWord.tail).1 hleftZero
     have hrightTag:=(em Q hQ
      (base.ay Q h) right hright hrightWord.tail).2 hrightOne
     have hfield:=congrArg ap.tag dE
     rw [ap.dR Q g base left hleft,
      ap.dR Q h base right hright,
      hleftTag,hrightTag] at hfield
     contradiction
   ·rcases hrightBoundary with hrightZero | hrightOne
    ·have hleftTag:=(em Q hQ
      (base.ay Q g) left hleft hleftWord.tail).2 hleftOne
     have hrightTag:=(em Q hQ
      (base.ay Q h) right hright hrightWord.tail).1 hrightZero
     have hfield:=congrArg ap.tag dE
     rw [ap.dR Q g base left hleft,
      ap.dR Q h base right hright,
      hleftTag,hrightTag] at hfield
     contradiction
    ·exact hleftOne.trans hrightOne.symm
private theorem ap.i4
  (Q:ℕ) (hQ:0< Q) (base:ac)
  (left right:al) (hleft:cj Q base left)
  (hright:cj Q base right)
  (dE:ap.bm Q base left=
   ap.bm Q base right):
  left=right:=by
 induction left generalizing base right with
 | nil=>
   cases right with
   | nil=> rfl
   | cons h tail=>
     have hbaseExterior:ao (base.aL Q)=.exterior:=by
      simpa only [ac.ah] using hleft.2.2
     have hbaseNon:=hright.iQ (by simp)
     exact (hbaseNon hbaseExterior).elim
 | cons g left ih=>
   cases right with
   | nil=>
     have hbaseNon:=hleft.iQ (by simp)
     have hbaseExterior:ao (base.aL Q)=.exterior:=by
      simpa only [ac.ah] using hright.2.2
     exact (hbaseNon hbaseExterior).elim
   | cons h right=>
     by_cases hleftTail:left=[]
     ·subst left
      by_cases hrightTail:right=[]
      ·subst right
       have hfield:=congrArg ap.fO dE
       have hgh:g=h:=by
        simpa [ap.bm] using hfield
       subst h
       rfl
      ·exact (fN Q hQ base g h right
        hrightTail hleft hright dE).elim
     ·by_cases hrightTail:right=[]
      ·subst right
       exact (fN Q hQ base h g left
        hleftTail hright hleft dE.symm).elim
      ·have hbaseNon:=hleft.iQ (by simp)
       have hhead:g=h:=by
        cases hbaseRegion:ao (base.aL Q) with
        | exterior=> exact (hbaseNon hbaseRegion).elim
        | boundaryZero=>
          obtain ⟨x,hshape⟩:=dZ Q
           hQ base (g::left) hbaseRegion hleft
          have:left=[]:=by simpa using congrArg List.tail hshape
          exact (hleftTail this).elim
        | boundaryOne=>
          have hg:=f2 Q hQ base g
           left hleftTail hbaseRegion hleft
          have hh:=f2 Q hQ base h
           right hrightTail hbaseRegion hright
          omega
        | interior=>
          have hregion:=iA Q hQ
           base g h left right hleftTail hrightTail hbaseRegion
           hleft hright dE
          apply gM Q hQ base
           g h hleft.jf hright.jf hbaseRegion
           (ao ((base.ay Q g).aL Q))
           (hleft.gL hleftTail)
          ·rfl
          ·exact hregion.symm ▸ rfl
       subst h
       have htailRecord:=
        ap.lk Q g base left right
         hleftTail hrightTail dE
       have c9:=ih (base.ay Q g) right hleft.tail
        hright.tail htailRecord
       rw [c9]
theorem ap.nK
  (W:aa) (Z0:ℕ) (e:az)
  (line:ac) (aY:al)
  (hactual:cK W Z0 e line aY):
  ∃ da:ap,
   ap.gX W Z0 e da line aY:=by
 rcases hactual with
  ⟨base,cE,aJ,fj,hbase,hsuffix,hbefore,
   hfirst,hexterior,hcontinuation⟩
 refine ⟨ap.bm W.ar.eta.den base aJ,?_⟩
 refine ⟨base,cE,aJ,fj,hbase,hsuffix,hbefore,
  hcontinuation,hexterior,?_,rfl⟩
 intro r hr
 let state:=base.ah W.ar.eta.den (aJ.take r)
 have dC:aZ W.ar.eta.den base
   (aJ.take r) state:=
  (cU _ _ _ _).2 rfl
 exact ⟨state,dC,hfirst r hr state dC⟩
private theorem mf {α:Type*} (aU:List α)
  (default:α) (dd:aU≠[]):aU.getLastD default∈aU:=by
 cases aU with
 | nil=> exact (dd rfl).elim
 | cons a tail=>
   simpa only [List.getLastD_cons] using
    (List.getLastD_mem_cons (l:=tail) (a:=a))
private theorem lP {α:Type*} (aU:List α)
  (default:α) (dd:aU≠[]):
  aU.dropLast++[aU.getLastD default]=aU:=by
 cases aU with
 | nil=> exact (dd rfl).elim
 | cons a tail=>
   have hcons:a::tail≠[]:=by simp
   rw [List.getLastD_cons,←List.getLast_eq_getLastD hcons]
   exact List.dropLast_append_getLast hcons
theorem ap.ng
  (Q m L bR:ℕ) (hQ:0< Q) (base line:ac)
  (aJ:al)
  (dC:aZ Q base aJ line)
  (hexterior:ao (line.aL Q)=.exterior)
  (hlength:aJ.length<=m) (hpositive:aJ.cb)
  (hgap:∀ g∈aJ,g<=L+bR+1):
  (ap.bm Q base aJ).Valid m L bR:=by
 by_cases hnil:aJ=[]
 ·subst aJ
  simp [ap.bm,ap.dG,
   ap.Valid]
 rw [ap.bm,dif_neg hnil]
 have hinteriorCount:
   ((List.range aJ.length).filter fun r=>
    ao ((base.ah Q (aJ.take r)).aL Q)=
     .interior).length<=m:=
  (List.length_filter_le _ _).trans (by simpa using hlength)
 have hboundaryCount:
   ((List.range aJ.length).filter fun r=>
    ao ((base.ah Q (aJ.take r)).aL Q)=
     .boundaryOne).length<=m:=
  (List.length_filter_le _ _).trans (by simpa using hlength)
 have hlastMem:aJ.getLastD 0∈aJ:=
  mf aJ 0 hnil
 have hlastPos:1<=aJ.getLastD 0:=
  hpositive _ hlastMem
 have hlastBound:aJ.getLastD 0<=L+bR+1:=
  hgap _ hlastMem
 have htagNotInitial:
   ap.ei
     (ao ((base.ah Q aJ.dropLast).aL Q))≠
    .dG:=by
  cases ao ((base.ah Q aJ.dropLast).aL Q)<;>
   simp [ap.ei]
 have hboundaryExit:
   ap.ei
      (ao ((base.ah Q aJ.dropLast).aL Q))=
     .boundaryOne->
    2<=aJ.getLastD 0:=by
  intro htag
  have hpre:
    ao ((base.ah Q aJ.dropLast).aL Q)=
     .boundaryOne:=by
   cases hregion:
     ao ((base.ah Q aJ.dropLast).aL Q)<;>
    simp [ap.ei,hregion] at htag
   rfl
  by_contra hnot
  have hlast:aJ.getLastD 0=1:=by omega
  have hlineEq:
    line=(base.ah Q aJ.dropLast).ay Q
     (aJ.getLastD 0):=by
   have hterminal:=
    (cU Q base line aJ).1
     dC
   rw [←lP aJ 0 hnil,
    ac.cO] at hterminal
   simpa only [ac.ah] using hterminal
  have hpreSlope:
    (base.ah Q aJ.dropLast).aL Q=1:=by
   unfold ao at hpre
   by_cases hzero:
     (base.ah Q aJ.dropLast).aL Q=0
   ·simp [hzero] at hpre
   rw [if_neg hzero] at hpre
   by_cases hone:
     (base.ah Q aJ.dropLast).aL Q=1
   ·exact hone
   rw [if_neg hone] at hpre
   split at hpre<;> contradiction
  have hnextSlope:
    ((base.ah Q aJ.dropLast).ay Q 1).aL Q=1:=by
   rw [ac.bE Q hQ,hpreSlope]
   norm_num
  have hnextClass:
    ao
      (((base.ah Q aJ.dropLast).ay Q 1).aL Q)=
     .boundaryOne:=by
   simp [hnextSlope,ao]
  rw [hlineEq,hlast,hnextClass] at hexterior
  contradiction
 refine ⟨hinteriorCount,hboundaryCount,?_,?_,hboundaryExit⟩
 ·intro htag
  exact (htagNotInitial htag).elim
 ·intro _htag
  exact ⟨hlastPos,hlastBound⟩
def cy (m L bR:ℕ):Set ap:=
 {da | da.Valid m L bR}
private def ef (da:ap):
  ℕ × (kI × (ℕ × ℕ)):=
 (da.fe,(da.tag,(da.fE,da.fO)))
private theorem fI:
  Function.Injective ef:=by
 intro a b h
 rcases a with ⟨ai,atag,ab,ae⟩
 rcases b with ⟨bi,bt,bb,be⟩
 simp only [ef] at h
 cases h
 rfl
theorem e1 (m L bR:ℕ):
  (cy m L bR).Finite/\
   (cy m L bR).ncard<=
    (m+1)*4*(m+1)*(L+bR+2):=by
 let box:Set (ℕ × (kI × (ℕ × ℕ))):=
  Set.Iic m ×ˢ
   (Set.univ ×ˢ (Set.Iic m ×ˢ Set.Iic (L+bR+1)))
 have hboxFinite:box.Finite:=by
  exact (Set.finite_Iic m).prod
   (Set.finite_univ.prod
    ((Set.finite_Iic m).prod (Set.finite_Iic (L+bR+1))))
 have hmaps:Set.MapsTo ef
   (cy m L bR) box:=by
  intro da dE
  change da.Valid m L bR at dE
  have hexit:da.fO<=L+bR+1:=by
   by_cases hinitial:da.tag=.dG
   ·have hrecordEq:=dE.2.2.1 hinitial
    rw [hrecordEq]
    simp [ap.dG]
   ·exact (dE.2.2.2.1 hinitial).2
  exact ⟨dE.1,Set.mem_univ _,dE.2.1,hexit⟩
 have himageFinite:
   (ef ''
    cy m L bR).Finite:=by
  apply hboxFinite.subset
  rintro _ ⟨da,dE,rfl⟩
  exact hmaps dE
 have hfinite:(cy m L bR).Finite:=
  Set.Finite.of_finite_image himageFinite
   (fI.injOn)
 refine ⟨hfinite,?_⟩
 calc
  (cy m L bR).ncard=
    (ef ''
     cy m L bR).ncard:=by
   symm
   exact Set.ncard_image_of_injective _ fI
  _<=box.ncard:=by
   apply Set.ncard_le_ncard _ hboxFinite
   rintro _ ⟨da,dE,rfl⟩
   exact hmaps dE
  _=(m+1)*4*(m+1)*(L+bR+2):=by
   have hcardExit:Fintype.card kI=4:=by decide
   have hnatCardExit:Nat.card kI=4:=by
    simpa [Nat.card_eq_fintype_card] using hcardExit
   have hpair:
     (Set.Iic (m,L+bR+1):Set (ℕ × ℕ)).ncard=
      (m+1)*(L+bR+2):=by
    rw [show (Set.Iic (m,L+bR+1):Set (ℕ × ℕ))=
      Set.Iic m ×ˢ Set.Iic (L+bR+1) by rfl,
     Set.ncard_prod,Set.ncard_Iic_nat,Set.ncard_Iic_nat]
   dsimp [box]
   rw [Set.ncard_prod,Set.ncard_Iic_nat,Set.ncard_prod,
    Set.ncard_univ,hnatCardExit,hpair]
   ring
theorem fv (μ:ℝ)
  (hμ:μ∉Set.Icc (0:ℝ) 1):
  0< aB μ:=by
 by_cases hneg:μ< 0
 ·rw [aB,if_pos hneg]
  linarith
 ·have hnonneg:0<=μ:=le_of_not_gt hneg
  have hgt:1< μ:=by
   by_contra hnot
   exact hμ ⟨hnonneg,le_of_not_gt hnot⟩
  rw [aB,if_neg hneg,if_pos hgt]
  linarith
theorem fH (μ:ℝ)
  (hμ:0< aB μ):
  μ∉Set.Icc (0:ℝ) 1:=by
 intro hmem
 rw [aB,if_neg (not_lt_of_ge hmem.1),
  if_neg (not_lt_of_ge hmem.2)] at hμ
 linarith
theorem nd (μ:ℚ)
  (hμ:(μ:ℝ)∉Set.Icc (0:ℝ) 1):
  ao μ=.exterior:=by
 unfold ao
 by_cases hzero:μ=0
 ·subst μ
  exact (hμ (by norm_num)).elim
 rw [if_neg hzero]
 by_cases hone:μ=1
 ·subst μ
  exact (hμ (by norm_num)).elim
 rw [if_neg hone]
 by_cases cp:0< μ/\μ< 1
 ·exfalso
  apply hμ
  exact ⟨by exact_mod_cast cp.1.le,
   by exact_mod_cast cp.2.le⟩
 ·simp [cp]
theorem mz (μ:ℝ) (aU:al)
  (dd:aU.cb) (hμ:μ∉Set.Icc (0:ℝ) 1):
  (2:ℝ)^aU.span*aB μ<=
   aB (e6 aU μ):=by
 induction aU generalizing μ with
 | nil=> simp [al.span,e6]
 | cons g gs ih=>
   have hg:1<=g:=dd g (by simp)
   have hgs:al.cb gs:=by
    intro x hx
    exact dd x (by simp [hx])
   let next:=(2:ℝ)^g*μ-1
   have hstep:
     (2:ℝ)^g*aB μ<=
      aB next:=by
    exact nG μ g hg hμ
   have hnextPos:0< aB next:=by
    have hleft:0< (2:ℝ)^g*aB μ:=
     mul_pos (by positivity) (fv μ hμ)
    exact lt_of_lt_of_le hleft hstep
   have hnext:next∉Set.Icc (0:ℝ) 1:=
    fH next hnextPos
   have c9:=ih next hgs hnext
   calc
    (2:ℝ)^al.span (g::gs)*aB μ=
      (2:ℝ)^al.span gs*
       ((2:ℝ)^g*aB μ):=by
     simp only [al.span,List.sum_cons,pow_add]
     ring
    _<=(2:ℝ)^al.span gs*aB next:=by
     exact mul_le_mul_of_nonneg_left hstep (by positivity)
    _<=aB (e6 gs next):=c9
    _=aB (e6 (g::gs) μ):=rfl
theorem jB (Q:ℕ) (hQ:0< Q)
  (line:ac)
  (hexterior:ao (line.aL Q)=.exterior):
  (1:ℝ)<=(Q:ℝ)*(line.H:ℝ)*
   aB (line.aL Q:ℝ):=by
 have hout:=fg (line.aL Q) hexterior
 have hQrQ:(0:ℚ)< Q:=by exact_mod_cast hQ
 have hHrQ:(0:ℚ)< line.H:=by exact_mod_cast line.gD
 have hdenQ:(0:ℚ)< (Q:ℚ)*line.H:=mul_pos hQrQ hHrQ
 have hQrR:(0:ℝ)< Q:=by exact_mod_cast hQ
 have hHrR:(0:ℝ)< line.H:=by exact_mod_cast line.gD
 by_cases hneg:(line.aL Q:ℝ)< 0
 ·have hnegQ:line.aL Q< 0:=by exact_mod_cast hneg
  have hKQ:(line.K:ℚ)< 0:=by
   rw [ac.aL] at hnegQ
   rcases (div_neg_iff.mp hnegQ) with hbad | hgood
   ·exact (not_lt_of_ge hdenQ.le hbad.2).elim
   ·exact hgood.1
  have hKneg:line.K< 0:=by exact_mod_cast hKQ
  have hK:line.K<=-1:=by omega
  have hid:
    (Q:ℝ)*(line.H:ℝ)*
      aB (line.aL Q:ℝ)=
     -(line.K:ℝ):=by
   rw [aB,if_pos hneg,ac.aL]
   push_cast
   field_simp [ne_of_gt hQrR,ne_of_gt hHrR]
  rw [hid]
  have hfinal:(1:ℤ)<=-line.K:=by omega
  exact_mod_cast hfinal
 ·have hnonneg:(0:ℝ)<=line.aL Q:=le_of_not_gt hneg
  have hgt:(1:ℝ)< line.aL Q:=by
   by_contra hnot
   exact hout ⟨hnonneg,le_of_not_gt hnot⟩
  have hgtQ:(1:ℚ)< line.aL Q:=by exact_mod_cast hgt
  have hKQ:(Q:ℚ)*line.H< line.K:=by
   rw [ac.aL] at hgtQ
   simpa using (lt_div_iff₀ hdenQ).mp hgtQ
  have hK:(Q:ℤ)*line.H+1<=line.K:=by exact_mod_cast hKQ
  have hid:
    (Q:ℝ)*(line.H:ℝ)*
      aB (line.aL Q:ℝ)=
     (line.K:ℝ)-(Q:ℝ)*line.H:=by
   rw [aB,if_neg hneg,if_pos hgt,
    ac.aL]
   push_cast
   field_simp [ne_of_gt hQrR,ne_of_gt hHrR]
  rw [hid]
  have hfinal:(1:ℤ)<=line.K-(Q:ℤ)*line.H:=by omega
  exact_mod_cast hfinal
private theorem hY
  (S:Set ℤ) (C J B:ℤ) (hJ:J< 0) (hB:0<=B)
  (hbound:∀ t∈S,0<=C+J*t/\C+J*t<=B):
  S.Finite/\
   (S.ncard:ℝ)<=1+(B:ℝ)/(-(J:ℝ)):=by
 let f:ℤ->ℤ:=fun t=> C+J*t
 have himage:f '' S⊆Set.Icc 0 B:=by
  rintro y ⟨t,ht,rfl⟩
  exact hbound t ht
 have hfimage:(f '' S).Finite:=
  (Set.finite_Icc 0 B).subset himage
 have hinj:Set.InjOn f S:=by
  intro x _ y _ hxy
  dsimp [f] at hxy
  apply mul_left_cancel₀ (ne_of_lt hJ)
  exact add_left_cancel hxy
 have hfinite:S.Finite:=
  Set.Finite.of_finite_image hfimage hinj
 refine ⟨hfinite,?_⟩
 by_cases hempty:S=∅
 ·rw [hempty,Set.ncard_empty]
  have hBreal:(0:ℝ)<=(B:ℝ):=by exact_mod_cast hB
  have hJreal:(0:ℝ)< -(J:ℝ):=by
   exact_mod_cast (neg_pos.mpr hJ)
  have hquot:(0:ℝ)<=(B:ℝ)/(-(J:ℝ)):=by
   exact div_nonneg hBreal hJreal.le
  norm_num
  linarith
 ·have hnonempty:S.Nonempty:=Set.nonempty_iff_ne_empty.mpr hempty
  let s:Finset ℤ:=hfinite.toFinset
  have hsne:s.Nonempty:=by
   rcases hnonempty with ⟨t,ht⟩
   exact ⟨t,by simpa [s] using ht⟩
  let lo:ℤ:=s.min' hsne
  let hi:ℤ:=s.max' hsne
  have hlo_mem:lo∈s:=by
   exact s.min'_mem hsne
  have hhi_mem:hi∈s:=by
   exact s.max'_mem hsne
  have hlohi:lo<=hi:=by
   exact s.min'_le hi hhi_mem
  have hsubset:s⊆Finset.Icc lo hi:=by
   intro t ht
   simp only [Finset.mem_Icc]
   exact ⟨s.min'_le t ht,s.le_max' t ht⟩
  have hcard_nat:s.card<=(Finset.Icc lo hi).card:=
   Finset.card_le_card hsubset
  rw [Int.card_Icc] at hcard_nat
  have hnonneg:0<=hi+1-lo:=by omega
  have hcard_int:(s.card:ℤ)<=hi+1-lo:=by
   have hcast:(s.card:ℤ)<=((hi+1-lo).toNat:ℤ):=by
    exact_mod_cast hcard_nat
   rwa [Int.toNat_of_nonneg hnonneg] at hcast
  have hncard_eq:S.ncard=s.card:=by
   simpa [s] using Set.ncard_eq_toFinset_card S hfinite
  have hcard_real:(S.ncard:ℝ)<=((hi+1-lo:ℤ):ℝ):=by
   rw [hncard_eq]
   exact_mod_cast hcard_int
  have hloS:lo∈S:=by
   simpa [s] using hlo_mem
  have hhiS:hi∈S:=by
   simpa [s] using hhi_mem
  have hspan_int:(-J)*(hi-lo)<=B:=by
   calc
    (-J)*(hi-lo)=
      (C+J*lo)-(C+J*hi):=by ring
    _<=B:=by
     linarith [(hbound lo hloS).2,(hbound hi hhiS).1]
  have hstep:(0:ℝ)< -(J:ℝ):=by
   exact_mod_cast (neg_pos.mpr hJ)
  have hspan_real₀:
    (-(J:ℝ))*((hi-lo:ℤ):ℝ)<=(B:ℝ):=by
   exact_mod_cast hspan_int
  have hspan_real:
    ((hi-lo:ℤ):ℝ)*(-(J:ℝ))<=(B:ℝ):=by
   simpa [mul_comm] using hspan_real₀
  have hspan_div:
    ((hi-lo:ℤ):ℝ)<=(B:ℝ)/(-(J:ℝ)):=
   (le_div_iff₀ hstep).2 hspan_real
  push_cast at hcard_real hspan_div
  linarith
theorem ns (Q:ℕ) (hQ:0< Q):
  ∃ Ccorr:ℝ,0< Ccorr/\∀ X:ℕ,∀ line:ac,
   (line.aL Q:ℝ)∉Set.Icc (0:ℝ) 1->
   {t:ℤ | b1 Q X
    (line.A+line.H*t) (line.C+line.K*t)}.Finite/\
   ({t:ℤ | b1 Q X
    (line.A+line.H*t) (line.C+line.K*t)}.ncard:ℝ)<=
    1+Ccorr*X/
     ((line.H:ℝ)*aB (line.aL Q)):=by
 refine ⟨5,by norm_num,?_⟩
 intro X line hslope
 let S:Set ℤ:=
  {t | b1 Q X
   (line.A+line.H*t) (line.C+line.K*t)}
 change S.Finite/\
  (S.ncard:ℝ)<=
   1+5*X/
    ((line.H:ℝ)*aB (line.aL Q))
 by_cases hX:X=0
 ·subst X
  have hsub:S.Subsingleton:=by
   intro t ht u hu
   change b1 Q 0
    (line.A+line.H*t) (line.C+line.K*t) at ht
   change b1 Q 0
    (line.A+line.H*u) (line.C+line.K*u) at hu
   rcases ht with ⟨hxt₀,hxt₁,_,_⟩
   rcases hu with ⟨hxu₀,hxu₁,_,_⟩
   have hxt:line.A+line.H*t=0:=by omega
   have hxu:line.A+line.H*u=0:=by omega
   apply mul_left_cancel₀ (ne_of_gt line.gD)
   linarith
  have hfinite:S.Finite:=hsub.finite
  refine ⟨hfinite,?_⟩
  have hcard:S.ncard<=1:=
   (Set.ncard_le_one hfinite).2 fun _ ht _ hu=> hsub ht hu
  have hcard_real:(S.ncard:ℝ)<=1:=by exact_mod_cast hcard
  simpa using hcard_real
 ·have hXone:1<=X:=Nat.one_le_iff_ne_zero.mpr hX
  have hQint:(0:ℤ)<=(Q:ℤ):=by omega
  let B:ℤ:=(Q:ℤ)*(3*(X:ℤ)+2)
  have hB:(0:ℤ)<=B:=by
   dsimp [B]
   positivity
  have hxwidth:3*(X:ℤ)+2<=5*X:=by
   exact_mod_cast (show 3*X+2<=5*X by omega)
  have hBfive:B<=5*(Q:ℤ)*X:=by
   dsimp [B]
   calc
    (Q:ℤ)*(3*(X:ℤ)+2)<=
      (Q:ℤ)*(5*X):=
     mul_le_mul_of_nonneg_left hxwidth hQint
    _=5*(Q:ℤ)*X:=by ring
  have hQrat:(0:ℚ)< (Q:ℚ):=by exact_mod_cast hQ
  have hHrat:(0:ℚ)< (line.H:ℚ):=by
   exact_mod_cast line.gD
  have hdenQ:(0:ℚ)< (Q:ℚ)*line.H:=
   mul_pos hQrat hHrat
  have hQr:(Q:ℝ)≠0:=by exact_mod_cast hQ.ne'
  have hHr:(line.H:ℝ)≠0:=by
   exact_mod_cast line.gD.ne'
  by_cases hneg:(line.aL Q:ℝ)< 0
  ·have hnegQ:line.aL Q< 0:=by exact_mod_cast hneg
   have hKQ:(line.K:ℚ)< 0:=by
    rw [ac.aL] at hnegQ
    simpa using (div_lt_iff₀ hdenQ).mp hnegQ
   have hK:line.K< 0:=by exact_mod_cast hKQ
   have hcount:=hY
    S line.C line.K B hK hB (by
     intro t ht
     change b1 Q X
      (line.A+line.H*t) (line.C+line.K*t) at ht
     rcases ht with ⟨_,hxhi,hrlo,hrhi⟩
     have hxplus:line.A+line.H*t+2<=
       3*(X:ℤ)+2:=by linarith
     have hprod:=mul_le_mul_of_nonneg_left hxplus hQint
     exact ⟨hrlo,hrhi.trans (by simpa [B] using hprod)⟩)
   have hminusK:(0:ℝ)< -(line.K:ℝ):=by
    exact_mod_cast (neg_pos.mpr hK)
   have hBfive_real:(B:ℝ)<=
     5*(Q:ℝ)*X:=by exact_mod_cast hBfive
   have hden_id:
     (line.H:ℝ)*(-(line.aL Q:ℝ))=
      -(line.K:ℝ)/(Q:ℝ):=by
    rw [ac.aL]
    push_cast
    field_simp [hQr,hHr]
   have hratio:(B:ℝ)/(-(line.K:ℝ))<=
     5*X/
      ((line.H:ℝ)*aB (line.aL Q)):=by
    rw [aB,if_pos hneg,hden_id]
    calc
     (B:ℝ)/(-(line.K:ℝ))<=
       (5*(Q:ℝ)*X)/(-(line.K:ℝ)):=
      (div_le_div_iff_of_pos_right hminusK).2 hBfive_real
     _=5*X/(-(line.K:ℝ)/(Q:ℝ)):=by
      field_simp [hQr,ne_of_lt hminusK]
   refine ⟨hcount.1,?_⟩
   nlinarith [hcount.2,hratio]
  ·have hnonneg:(0:ℝ)<=(line.aL Q:ℝ):=
    le_of_not_gt hneg
   have hgt:(1:ℝ)< line.aL Q:=by
    by_contra hnot
    exact hslope ⟨hnonneg,le_of_not_gt hnot⟩
   have hgtQ:(1:ℚ)< line.aL Q:=by exact_mod_cast hgt
   have hKQ:(Q:ℚ)*line.H< line.K:=by
    rw [ac.aL] at hgtQ
    exact (one_lt_div hdenQ).mp hgtQ
   have hK:(Q:ℤ)*line.H< line.K:=by exact_mod_cast hKQ
   let Ccomp:ℤ:=(Q:ℤ)*(line.A+2)-line.C
   let J:ℤ:=(Q:ℤ)*line.H-line.K
   have hJ:J< 0:=by
    dsimp [J]
    omega
   have hcount:=hY
    S Ccomp J B hJ hB (by
     intro t ht
     change b1 Q X
      (line.A+line.H*t) (line.C+line.K*t) at ht
     rcases ht with ⟨_,hxhi,hrlo,hrhi⟩
     have hxplus:line.A+line.H*t+2<=
       3*(X:ℤ)+2:=by linarith
     have hprod:=mul_le_mul_of_nonneg_left hxplus hQint
     have hid:Ccomp+J*t=
       (Q:ℤ)*(line.A+line.H*t+2)-
        (line.C+line.K*t):=by
      dsimp [Ccomp,J]
      ring
     rw [hid]
     exact ⟨sub_nonneg.mpr hrhi,
      (sub_le_self _ hrlo).trans (by simpa [B] using hprod)⟩)
   have hminusJ:(0:ℝ)< -(J:ℝ):=by
    exact_mod_cast (neg_pos.mpr hJ)
   have hBfive_real:(B:ℝ)<=
     5*(Q:ℝ)*X:=by exact_mod_cast hBfive
   have hden_id:
     (line.H:ℝ)*((line.aL Q:ℝ)-1)=
      -(J:ℝ)/(Q:ℝ):=by
    dsimp [J]
    rw [ac.aL]
    push_cast
    field_simp [hQr,hHr]
    ring
   have hratio:(B:ℝ)/(-(J:ℝ))<=
     5*X/
      ((line.H:ℝ)*aB (line.aL Q)):=by
    rw [aB,if_neg hneg,if_pos hgt,hden_id]
    calc
     (B:ℝ)/(-(J:ℝ))<=
       (5*(Q:ℝ)*X)/(-(J:ℝ)):=
      (div_le_div_iff_of_pos_right hminusJ).2 hBfive_real
     _=5*X/(-(J:ℝ)/(Q:ℝ)):=by
      field_simp [hQr,ne_of_lt hminusJ]
   refine ⟨hcount.1,?_⟩
   nlinarith [hcount.2,hratio]
theorem mS (Q:ℕ) (hQ:0< Q):
  ∃ Coff:ℝ,0< Coff/\∀ X:ℕ,∀ line:ac,
   ∀ aU:al,aU.cb->
   ao (line.aL Q)=.exterior->
   (bI Q X line aU).Finite/\
    ((bI Q X line aU).ncard:ℝ)<=
     1+Coff*X*(2:ℝ)^(-(aU.span:ℤ)):=by
 rcases ns Q hQ with ⟨Ccorr,hCcorr,hcorr⟩
 have hQr:(0:ℝ)< Q:=by exact_mod_cast hQ
 refine ⟨Ccorr*Q,mul_pos hCcorr hQr,?_⟩
 intro X line aU dd hexterior
 let cE:=line.ah Q aU
 have hinitialOutside:=fg (line.aL Q) hexterior
 have hinitialDistance:
   (1:ℝ)<=(Q:ℝ)*(line.H:ℝ)*
    aB (line.aL Q:ℝ):=
  jB Q hQ line hexterior
 have hamplify:
   (2:ℝ)^aU.span*aB (line.aL Q:ℝ)<=
    aB (cE.aL Q:ℝ):=by
  rw [ac.iY Q hQ line aU]
  exact mz (line.aL Q:ℝ) aU dd hinitialOutside
 have hfinishDistance:0< aB (cE.aL Q:ℝ):=by
  have hleft:
    0< (2:ℝ)^aU.span*
     aB (line.aL Q:ℝ):=
   mul_pos (by positivity)
    (fv (line.aL Q:ℝ) hinitialOutside)
  exact lt_of_lt_of_le hleft hamplify
 have hfinishOutside:
   (cE.aL Q:ℝ)∉Set.Icc (0:ℝ) 1:=
  fH (cE.aL Q:ℝ) hfinishDistance
 let corridor:Set ℤ:=
  {t | b1 Q X
   (cE.A+cE.H*t) (cE.C+cE.K*t)}
 have hsubset:bI Q X line aU⊆corridor:=by
  intro t ht
  change b1 Q X
    (line.A+line.H*t) (line.C+line.K*t)/\
   b1 Q X
    (cE.A+cE.H*t) (cE.C+cE.K*t) at ht
  exact ht.2
 have hcorridor:corridor.Finite/\
   (corridor.ncard:ℝ)<=
    1+Ccorr*X/
     ((cE.H:ℝ)*aB (cE.aL Q)):=by
  simpa [corridor] using hcorr X cE hfinishOutside
 refine ⟨hcorridor.1.subset hsubset,?_⟩
 have hncardNat:=Set.ncard_le_ncard hsubset hcorridor.1
 have hncardReal:
   ((bI Q X line aU).ncard:ℝ)<=
    (corridor.ncard:ℝ):=by exact_mod_cast hncardNat
 calc
  ((bI Q X line aU).ncard:ℝ)<=
    (corridor.ncard:ℝ):=hncardReal
  _<=1+Ccorr*X/
     ((cE.H:ℝ)*aB (cE.aL Q)):=
   hcorridor.2
  _<=1+(Ccorr*Q)*X*(2:ℝ)^(-(aU.span:ℤ)):=by
   have hH:(cE.H:ℝ)=line.H:=by
    exact_mod_cast ac.gh Q line aU
   have hlineH:(0:ℝ)< line.H:=by exact_mod_cast line.gD
   have hden:
     0< (cE.H:ℝ)*aB (cE.aL Q):=
    mul_pos (by simpa [hH] using hlineH) hfinishDistance
   have hpow:(0:ℝ)< (2:ℝ)^aU.span:=by positivity
   have hdenprod:
     (2:ℝ)^aU.span<=
      (Q:ℝ)*((cE.H:ℝ)*
       aB (cE.aL Q)):=by
    rw [hH]
    calc
     (2:ℝ)^aU.span<=
       (2:ℝ)^aU.span*
        ((Q:ℝ)*(line.H:ℝ)*
         aB (line.aL Q:ℝ)):=by
      nlinarith [hinitialDistance]
     _<=(Q:ℝ)*(line.H:ℝ)*
        aB (cE.aL Q:ℝ):=by
      have:=mul_le_mul_of_nonneg_left hamplify
       (mul_nonneg hQr.le hlineH.le)
      nlinarith
     _=(Q:ℝ)*((line.H:ℝ)*
        aB (cE.aL Q:ℝ)):=by ring
   have hratio:
     Ccorr*X/
       ((cE.H:ℝ)*aB (cE.aL Q))<=
      (Ccorr*Q)*X/(2:ℝ)^aU.span:=by
    rw [div_le_div_iff₀ hden hpow]
    have hnonneg:(0:ℝ)<=Ccorr*X:=by positivity
    nlinarith [mul_le_mul_of_nonneg_left hdenprod hnonneg]
   have hzpow:
     (Ccorr*Q)*X/(2:ℝ)^aU.span=
      (Ccorr*Q)*X*(2:ℝ)^(-(aU.span:ℤ)):=by
    rw [zpow_neg,zpow_natCast]
    ring
   rw [←hzpow]
   linarith
def gW (W:aa) (bz:al):al:=
 bz.bQ (Nat.floor (W.af.d1*W.L))
structure cM where
 da:ap
 aU:al
 deriving DecidableEq,Repr
def en (W:aa) (Z0 bR:ℕ)
  (e:az) (bG:cM):Prop:=
 bG.da.Valid W.m W.L bR/\bG.aU.cb/\
  ∃ line:ac,∃ aY:al,
   ap.gX W Z0 e bG.da line aY/\
   dT W.ar.eta.den line aY/\
   bG.aU=gW W aY
def bN (W:aa) (Z0 bR:ℕ):
  Set cM:=
 {bG | ∃ e:az,
  ct W Z0 e/\en W Z0 bR e bG}
def c0 (W:aa) (bR:ℕ):ℕ:=
 Nat.floor (W.af.d1*W.L)+W.L+bR+1
def b2 (W:aa) (Z0:ℕ):Finset ℕ:=by
 classical
 exact W.bH.filter fun k=>
  ∃ T:ℝ,ct W Z0 (k,T)
private def nk:ac where
 A:=0
 C:=0
 H:=1
 K:=0
 gD:=by norm_num
private def eX (W:aa) (Z0:ℕ)
  (p:al):Prop:=
 ∃ line:ac,
  cD W Z0 p line/\Int.gcd line.H line.K=1
private noncomputable def bO (W:aa) (Z0:ℕ)
  (p:al):ac:=by
 classical
 exact if h:eX W Z0 p then Classical.choose h
  else nk
private theorem mb (W:aa) (Z0:ℕ)
  (p:al) (h:eX W Z0 p):
  cD W Z0 p (bO W Z0 p)/\
   Int.gcd (bO W Z0 p).H
    (bO W Z0 p).K=1:=by
 rw [bO,dif_pos h]
 exact Classical.choose_spec h
structure c2 (W:aa) (Z0:ℕ)
  (lineFor:al->ac) where
 cF:ℕ
 nx:ℝ
 nA:W.s<=cF
 oz:ct W Z0 (cF,nx)
 aJ:al
 aY:al
 fj:al
 da:ap
 aU:al
 gg:ℤ
 oi:
  cD W Z0 (ak W cF)
   (lineFor (ak W cF))
 ny:
  aE W cF=aJ++aY++fj
 jK:∀ r< aJ.length,
  ao
   (((lineFor (ak W cF)).ah
    W.ar.eta.den (aJ.take r)).aL W.ar.eta.den)≠
   .exterior
 kt:
  ao
   (((lineFor (ak W cF)).ah
    W.ar.eta.den aJ).aL W.ar.eta.den)=.exterior
 mB:
  dT W.ar.eta.den
   ((lineFor (ak W cF)).ah
    W.ar.eta.den aJ) aY
 nz:da=ap.bm W.ar.eta.den
  (lineFor (ak W cF)) aJ
 oy:aU=gW W aY
 jJ:
  let p:=ak W cF
  let line:=lineFor p
  ((W.ag.a (cF-W.s)+p.span:ℕ):ℤ)=
    line.A+line.H*gg/\
   bF W.ar (W.ag.a (cF-W.s)+p.span)=
    line.C+line.K*gg
 nQ:gg∈bI
  W.ar.eta.den W.X
   ((lineFor (ak W cF)).ah
    W.ar.eta.den aJ) aU
namespace c2
def je {W:aa} {Z0:ℕ} {lineFor:al->ac}
  (source:c2 W Z0 lineFor):ac:=
 lineFor (ak W source.cF)
def ou {W:aa} {Z0:ℕ}
  {lineFor:al->ac} (source:c2 W Z0 lineFor):
  cV:=source.je.aq
def jc {W:aa} {Z0:ℕ} {lineFor:al->ac}
  (source:c2 W Z0 lineFor):ac:=
 source.je.ah W.ar.eta.den source.aJ
def lW {W:aa} {Z0:ℕ} {lineFor:al->ac}
  (source:c2 W Z0 lineFor):
  al × ap × al × ℤ:=
 (ak W source.cF,source.da,source.aU,
  source.gg)
theorem lS {W:aa} {Z0:ℕ}
  {lineFor:al->ac}
  (left right:c2 W Z0 lineFor)
  (hcode:left.lW=right.lW):left.cF=right.cF:=by
 simp only [lW,Prod.mk.injEq] at hcode
 rcases hcode with ⟨hprefix,_hrecord,_hword,hparameter⟩
 have hline:
   lineFor (ak W left.cF)=
    lineFor (ak W right.cF):=congrArg lineFor hprefix
 have hcoordinateInt:
   ((W.ag.a (left.cF-W.s)+
     (ak W left.cF).span:ℕ):ℤ)=
    ((W.ag.a (right.cF-W.s)+
     (ak W right.cF).span:ℕ):ℤ):=by
  calc
   ((W.ag.a (left.cF-W.s)+
     (ak W left.cF).span:ℕ):ℤ)=
     (lineFor (ak W left.cF)).A+
      (lineFor (ak W left.cF)).H*left.gg:=
    left.jJ.1
   _=(lineFor (ak W right.cF)).A+
      (lineFor (ak W right.cF)).H*right.gg:=by
    rw [hline,hparameter]
   _=((W.ag.a (right.cF-W.s)+
     (ak W right.cF).span:ℕ):ℤ):=
    right.jJ.1.symm
 have hcoordinate:
   W.ag.a (left.cF-W.s)+
     (ak W left.cF).span=
    W.ag.a (right.cF-W.s)+
     (ak W right.cF).span:=by
  exact_mod_cast hcoordinateInt
 have hvalues:W.ag.a (left.cF-W.s)=
   W.ag.a (right.cF-W.s):=by
  rw [hprefix] at hcoordinate
  omega
 have hindices:left.cF-W.s=right.cF-W.s:=
  W.ag.b8.injective hvalues
 have hleftOffset:=left.nA
 have hrightOffset:=right.nA
 omega
theorem k9 {W:aa} {Z0:ℕ}
  {lineFor:al->ac}
  (hQ:0< W.ar.eta.den)
  (left right:c2 W Z0 lineFor)
  (hprefix:ak W left.cF=
   ak W right.cF)
  (dE:left.da=right.da):
  left.aJ=right.aJ:=by
 have hline:
   lineFor (ak W left.cF)=
    lineFor (ak W right.cF):=congrArg lineFor hprefix
 have hleftPrefix:left.aJ.IsPrefix
   (aE W left.cF):=
  ⟨left.aY++left.fj,by
   simpa only [List.append_assoc] using left.ny.symm⟩
 have hrightPrefix:right.aJ.IsPrefix
   (aE W right.cF):=
  ⟨right.aY++right.fj,by
   simpa only [List.append_assoc] using right.ny.symm⟩
 have hleftWord:cj W.ar.eta.den
   (lineFor (ak W left.cF)) left.aJ:=by
  refine ⟨?_,left.jK,left.kt⟩
  intro g hg
  exact dM W left.cF g
   (hleftPrefix.mem hg)
 have hrightWord:cj W.ar.eta.den
   (lineFor (ak W right.cF)) right.aJ:=by
  refine ⟨?_,right.jK,right.kt⟩
  intro g hg
  exact dM W right.cF g
   (hrightPrefix.mem hg)
 have hrecordWords:
   ap.bm W.ar.eta.den
     (lineFor (ak W left.cF)) left.aJ=
    ap.bm W.ar.eta.den
     (lineFor (ak W right.cF)) right.aJ:=by
  calc
   _=left.da:=left.nz.symm
   _=right.da:=dE
   _=_:=right.nz
 rw [←hline] at hrightWord hrecordWords
 exact ap.i4
  W.ar.eta.den hQ
  (lineFor (ak W left.cF)) left.aJ right.aJ
  hleftWord hrightWord hrecordWords
end c2
private theorem fB (W:aa) (Z0 k:ℕ)
  (hk:k∈bv W Z0):W.s<=k:=by
 classical
 rw [bv,Finset.mem_filter] at hk
 rcases hk.2 with ⟨T,hT,hlarge⟩
 by_contra hnot
 have hspan:W.a5 k=0:=by
  simp [aa.a5,hnot]
 have hTnonneg:0<=T:=le_trans (by positivity) hT.1
 have hexcess:W.a2 (k,T)=0:=by
  rw [aa.a2,hspan]
  simp only [Nat.cast_zero,zero_sub]
  rw [max_eq_right]
  have heps:0<=W.e4*W.L:=
   mul_nonneg W.f5 (by positivity)
  linarith
 rw [hexcess] at hlarge
 have hnonneg:(0:ℝ)<=W.m*Z0:=by positivity
 linarith
private theorem ie (W:aa)
  (Z0 k:ℕ) (hk:k∈bv W Z0):
  a8 W.ag k∈W.aI k:=by
 have hsk:=fB W Z0 k hk
 rw [fl W k hsk]
 unfold aA
 rw [List.mem_map]
 refine ⟨W.s,?_,?_⟩
 ·simp [aa.m]
 ·congr 1
  omega
private theorem io
  (W:aa) (Z0 k G:ℕ) (hk:k∈bv W Z0)
  (hgap:∀ g∈W.aI k,g<=G) (hGX:G<=W.X):
  W.ag.a (k+1)<=3*W.X:=by
 have hkAnchor:k∈W.bH:=by
  classical
  rw [bv,Finset.mem_filter] at hk
  exact hk.1
 have hkUpper:W.ag.a k<=2*W.X:=by
  classical
  simpa [aa.bH] using (Finset.mem_filter.mp hkAnchor).2.2
 have hlast:=hgap (a8 W.ag k)
  (ie W Z0 k hk)
 have hmono:=W.ag.b8 (Nat.lt_succ_self k)
 have hendpoint:
   W.ag.a k+a8 W.ag k=
    W.ag.a (k+1):=by
  simp only [a8]
  exact Nat.add_sub_of_le hmono.le
 omega
private theorem gq
  (W:aa) (Z0 k bR:ℕ)
  (hk:k∈bv W Z0) (line:ac)
  (hoccurrence:cD W Z0 (ak W k) line)
  (aJ aU:al)
  (hbefore:aJ.IsPrefix (aE W k))
  (hcombined:(aJ++aU).IsPrefix (aE W k))
  (hgap:∀ g∈W.aI k,
   g<=W.L+bR+1)
  (hgapScale:W.L+bR+1<=W.X):
  ∃ t:ℤ,
   (((W.ag.a (k-W.s)+
     (ak W k).span:ℕ):ℤ)=
     line.A+line.H*t/\
    bF W.ar
      (W.ag.a (k-W.s)+
       (ak W k).span)=
     line.C+line.K*t)/\
   t∈bI W.ar.eta.den W.X
    (line.ah W.ar.eta.den aJ) aU:=by
 let p:=ak W k
 let i:=k-W.s
 let j:=i+p.length
 have hsk:=fB W Z0 k hk
 have hpword:p=aA W.ag i p.length:=
  dc W Z0 k p hk rfl
 have hpspan:=fz W.ag i p.length
 rw [←hpword] at hpspan
 have hstart:W.ag.a i+p.span=W.ag.a j:=by
  have hmono:=W.ag.b8.monotone
   (show i<=i+p.length by omega)
  dsimp [j]
  omega
 have hcontains:=hoccurrence k hk rfl
 rcases hcontains with ⟨t,hx,hr⟩
 have hxStart:(W.ag.a j:ℤ)=line.A+line.H*t:=by
  rw [←hstart]
  exact hx
 have hrStart:bF W.ar (W.ag.a j)=
   line.C+line.K*t:=by
  rw [←hstart]
  exact hr
 have hbeforeWord:aJ=aA W.ag j aJ.length:=by
  simpa [i,p,j] using
   ck W Z0 k hsk hk
    aJ hbefore
 have hcombinedWord:aJ++aU=
   aA W.ag j (aJ++aU).length:=by
  simpa [i,p,j] using
   ck W Z0 k hsk hk
    (aJ++aU) hcombined
 have hbeforeParameter:=
  line.dN
   W.ar.eta.den W.ar rfl W.ag j aJ.length t
    hxStart hrStart
 rw [←hbeforeWord] at hbeforeParameter
 have hcombinedParameter:=
  line.dN
   W.ar.eta.den W.ar rfl W.ag j
    (aJ++aU).length t hxStart hrStart
 rw [←hcombinedWord] at hcombinedParameter
 have hpLength:p.length<=W.m:=by
  exact (al.it (W.aI k) _).trans
   (ed W k)
 have hactual:aE W k=
   aA W.ag j (W.m-p.length):=by
  simpa [i,p,j] using
   eR W Z0 k hsk hk
 have hbeforeLength:aJ.length<=W.m-p.length:=by
  have h:=hbefore.length_le
  rw [hactual] at h
  simpa [aA] using h
 have hcombinedLength:(aJ++aU).length<=W.m-p.length:=by
  have h:=hcombined.length_le
  rw [hactual] at h
  simpa [aA] using h
 have hbeforeIndex:j+aJ.length<=k+1:=by
  dsimp [i,j]
  rw [aa.m] at hpLength hbeforeLength
  omega
 have hcombinedIndex:j+(aJ++aU).length<=k+1:=by
  dsimp [i,j]
  rw [aa.m] at hpLength hcombinedLength
  omega
 have hanchorEnd:W.ag.a (k+1)<=3*W.X:=
  io W Z0 k
   (W.L+bR+1) hk hgap hgapScale
 have hbeforeEnd:W.ag.a (j+aJ.length)<=3*W.X:=
  (W.ag.b8.monotone hbeforeIndex).trans hanchorEnd
 have hcombinedEnd:
   W.ag.a (j+(aJ++aU).length)<=3*W.X:=
  (W.ag.b8.monotone hcombinedIndex).trans hanchorEnd
 have admissibleAt (n:ℕ)
   (hn:W.ag.a n<=3*W.X):
   b1 W.ar.eta.den W.X
    (W.ag.a n) (bF W.ar (W.ag.a n)):=by
  refine ⟨?_,?_,(ia W.ar).2.1 _,
   (ia W.ar).2.2.1 _⟩
  ·have hx:(0:ℤ)<=W.ag.a n:=by positivity
   have hX:(0:ℤ)<=W.X:=by positivity
   omega
  ·exact_mod_cast hn
 refine ⟨t,?_,?_⟩
 ·simpa [p,i] using And.intro hx hr
 ·change b1 W.ar.eta.den W.X
    ((line.ah W.ar.eta.den aJ).A+
     (line.ah W.ar.eta.den aJ).H*t)
    ((line.ah W.ar.eta.den aJ).C+
     (line.ah W.ar.eta.den aJ).K*t)/\
   b1 W.ar.eta.den W.X
    (((line.ah W.ar.eta.den aJ).ah
     W.ar.eta.den aU).A+
     ((line.ah W.ar.eta.den aJ).ah
      W.ar.eta.den aU).H*t)
    (((line.ah W.ar.eta.den aJ).ah
     W.ar.eta.den aU).C+
     ((line.ah W.ar.eta.den aJ).ah
      W.ar.eta.den aU).K*t)
  constructor
  ·rw [←hbeforeParameter.1,←hbeforeParameter.2]
   exact admissibleAt _ hbeforeEnd
  ·rw [←ac.cO,
    ←hcombinedParameter.1,←hcombinedParameter.2]
   exact admissibleAt _ hcombinedEnd
private theorem iB
  (W:aa) (Z0:ℕ) (e:az)
  (da:ap) (line:ac)
  (aY:al)
  (hdescribe:ap.gX W Z0 e da line aY):
  aY<+aE W e.1:=by
 rcases hdescribe with
  ⟨base,cE,aJ,fj,_hbase,hsuffix,_hbefore,
   _hcontinuation,_hexterior,_hfirst,_hrecord⟩
 rw [hsuffix]
 exact (List.sublist_append_right aJ aY).trans
  (List.sublist_append_left (aJ++aY) fj)
private theorem jo
  (W:aa) (Z0 bR:ℕ)
  (hQ:0< W.ar.eta.den)
  (hcutoff:1< aD W)
  (e:az) (he:ct W Z0 e)
  (bG:cM)
  (cu:en W Z0 bR e bG)
  (ch:eX W Z0
   (ak W e.1))
  (hgap:∀ g∈W.aI e.1,
   g<=W.L+bR+1)
  (hgapScale:W.L+bR+1<=W.X):
  ∃ source:c2 W Z0 (bO W Z0),
   source.cF=e.1/\source.da=bG.da/\
    source.aU=bG.aU:=by
 rcases cu with
  ⟨_hrecordValid,hwordPositive,jc,aY,
   hdescribe,_hexteriorTrajectory,hwordEq⟩
 rcases hdescribe with
  ⟨base,_finish,aJ,fj,hbase,hsuffix,hbeforeTrajectory,
   _hcontinuationTrajectory,hexitExterior,hfirst,hrecordEq⟩
 let p:=ak W e.1
 have hchosen:=mb W Z0 p ch
 have hcanonical:
   (bO W Z0 p).aq=
    base.aq:=by
  apply fb W Z0 p hcutoff he.2.1
  ·exact hchosen.1
  ·exact hbase
 have hslope:(bO W Z0 p).aL W.ar.eta.den=
   base.aL W.ar.eta.den:=by
  calc
   (bO W Z0 p).aL W.ar.eta.den=
     (bO W Z0 p).aq.aL
      W.ar.eta.den:=
    (ac.cA W.ar.eta.den hQ _).symm
   _=base.aq.aL W.ar.eta.den:=by
    rw [hcanonical]
   _=base.aL W.ar.eta.den:=
    ac.cA W.ar.eta.den hQ _
 have hchosenFirst:∀ r< aJ.length,
   ao
    (((bO W Z0 p).ah W.ar.eta.den
     (aJ.take r)).aL W.ar.eta.den)≠.exterior:=by
  intro r hr
  rcases hfirst r hr with ⟨state,hstate,hbaseNon⟩
  have hstateEq:state=
    base.ah W.ar.eta.den (aJ.take r):=
   (cU _ _ _ _).1 hstate
  subst state
  rw [ac.cC
   W.ar.eta.den hQ (bO W Z0 p) base
   (aJ.take r) hslope]
  exact hbaseNon
 have hexitEq:jc=
   base.ah W.ar.eta.den aJ:=
  (cU _ _ _ _).1 hbeforeTrajectory
 have hchosenExit:
   ao
    (((bO W Z0 p).ah W.ar.eta.den
     aJ).aL W.ar.eta.den)=.exterior:=by
  rw [ac.cC
   W.ar.eta.den hQ (bO W Z0 p) base aJ hslope,
   ←hexitEq]
  exact hexitExterior
 have hbeforePrefix:aJ.IsPrefix (aE W e.1):=
  ⟨aY++fj,by
   simpa only [List.append_assoc] using hsuffix.symm⟩
 have hcontinuationSub:aY<+aE W e.1:=by
  rw [hsuffix]
  exact (List.sublist_append_right aJ aY).trans
   (List.sublist_append_left (aJ++aY) fj)
 have hcontinuationPositive:aY.cb:=by
  intro g hg
  exact dM W e.1 g
   (hcontinuationSub.subset hg)
 have hchosenContinuation:dT W.ar.eta.den
   ((bO W Z0 p).ah W.ar.eta.den aJ)
   aY:=
  eT W.ar.eta.den hQ _ _
   hcontinuationPositive hchosenExit
 have hrecordChosen:bG.da=
   ap.bm W.ar.eta.den
    (bO W Z0 p) aJ:=by
  calc
   bG.da=ap.bm W.ar.eta.den
     base aJ:=hrecordEq
   _=ap.bm W.ar.eta.den
     (bO W Z0 p) aJ:=
    ap.k4 W.ar.eta.den hQ
     base (bO W Z0 p) aJ hslope.symm
 have hwordPrefix:bG.aU.IsPrefix aY:=by
  rw [hwordEq]
  exact al.bX _ _
 have hcombinedPrefix:(aJ++bG.aU).IsPrefix
   (aE W e.1):=by
  rcases hwordPrefix with ⟨tail,c9⟩
  refine ⟨tail++fj,?_⟩
  calc
   (aJ++bG.aU)++(tail++fj)=
     aJ++(bG.aU++tail)++fj:=by
    simp only [List.append_assoc]
   _=aJ++aY++fj:=by rw [c9]
   _=aE W e.1:=hsuffix.symm
 have hkHigh:e.1∈bv W Z0:=by
  classical
  rw [bv,Finset.mem_filter]
  exact ⟨he.1.1.1,e.2,he.1.1.2,he.1.2⟩
 have hparameter:=gq
  W Z0 e.1 bR hkHigh (bO W Z0 p) hchosen.1
   aJ bG.aU hbeforePrefix hcombinedPrefix hgap hgapScale
 rcases hparameter with ⟨gg,hinitial,hadmissible⟩
 let source:c2 W Z0 (bO W Z0):=
  {cF:=e.1
   nx:=e.2
   nA:=fB W Z0 e.1 hkHigh
   oz:=he
   aJ:=aJ
   aY:=aY
   fj:=fj
   da:=bG.da
   aU:=bG.aU
   gg:=gg
   oi:=by simpa only [p] using hchosen.1
   ny:=hsuffix
   jK:=by simpa only [p] using hchosenFirst
   kt:=by simpa only [p] using hchosenExit
   mB:=by simpa only [p] using hchosenContinuation
   nz:=by simpa only [p] using hrecordChosen
   oy:=hwordEq
   jJ:=by simpa only [p] using hinitial
   nQ:=by simpa only [p] using hadmissible}
 exact ⟨source,rfl,rfl,rfl⟩
private theorem i6
  (W:aa) (Z0 bR:ℕ)
  (hQ:0< W.ar.eta.den) (Coff:ℝ) (_hCoff:0< Coff)
  (hfixed:∀ X:ℕ,∀ line:ac,∀ aU:al,
   aU.cb->
   ao (line.aL W.ar.eta.den)=.exterior->
   (bI W.ar.eta.den X line aU).Finite/\
    ((bI W.ar.eta.den X line aU).ncard:ℝ)<=
     1+Coff*X*(2:ℝ)^(-(aU.span:ℤ)))
  (hsignaturesFinite:(bN W Z0 bR).Finite)
  (bT:{k//k∈b2 W Z0}->
   c2 W Z0 (bO W Z0))
  (cP:{k//k∈b2 W Z0}->cM)
  (hanchor:∀ k,(bT k).cF=k.1)
  (hsignature:∀ k,cP k∈bN W Z0 bR)
  (dE:∀ k,(bT k).da=(cP k).da)
  (dd:∀ k,(bT k).aU=(cP k).aU)
  (hsmall:∀ k,
   Coff*W.X*(2:ℝ)^(-((bT k).aU.span:ℤ))<=1):
  (b2 W Z0).card<=
   (bf W Z0).card*
    (bN W Z0 bR).ncard*2:=by
 classical
 let Anchor:={k//k∈b2 W Z0}
 let signatures:Finset cM:=
  hsignaturesFinite.toFinset
 let codes:Finset (al × cM):=
  (bf W Z0).product signatures
 let fibre:al × cM->Finset Anchor:=fun lW=>
  Finset.univ.filter fun k=>
   (ak W k.1,cP k)=lW
 have highOfAnchor (k:Anchor):k.1∈bv W Z0:=by
  have hpair:=(bT k).oz
  rw [hanchor k] at hpair
  rw [bv,Finset.mem_filter]
  exact ⟨hpair.1.1.1,(bT k).nx,
   hpair.1.1.2,hpair.1.2⟩
 have hprefixMem (k:Anchor):
   ak W k.1∈bf W Z0:=by
  rw [bf,Finset.mem_image]
  exact ⟨k.1,highOfAnchor k,rfl⟩
 have hcodes (k:Anchor):
   (ak W k.1,cP k)∈codes:=by
  change (ak W k.1,cP k)∈
   (bf W Z0).product signatures
  exact Finset.mem_product.mpr ⟨hprefixMem k,by
   simpa only [signatures,Set.Finite.mem_toFinset] using hsignature k⟩
 have hcover:(Finset.univ:Finset Anchor)⊆codes.biUnion fibre:=by
  intro k _hk
  rw [Finset.mem_biUnion]
  refine ⟨(ak W k.1,cP k),hcodes k,?_⟩
  change k∈(Finset.univ:Finset Anchor).filter fun j=>
   (ak W j.1,cP j)=
    (ak W k.1,cP k)
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _,rfl⟩
 have hfibreCard:∀ lW∈codes,(fibre lW).card<=2:=by
  intro lW hcode
  by_cases hempty:fibre lW=∅
  ·simp [hempty]
  ·obtain ⟨dg,hbaseAnchor⟩:=Finset.nonempty_iff_ne_empty.mpr hempty
   let parameters:Finset ℤ:=
    (fibre lW).image fun k=> (bT k).gg
   have hparameterInjective:Set.InjOn
     (fun k:Anchor=> (bT k).gg) (fibre lW):=by
    intro left hleft right hright hparameter
    have hleftCode:=(Finset.mem_filter.mp hleft).2
    have hrightCode:=(Finset.mem_filter.mp hright).2
    have hprefixValues:ak W left.1=
      ak W right.1:=by
     exact congrArg Prod.fst (hleftCode.trans hrightCode.symm)
    have hsignatureValues:cP left=cP right:=by
     exact congrArg Prod.snd (hleftCode.trans hrightCode.symm)
    have hsourcePrefix:ak W (bT left).cF=
      ak W (bT right).cF:=by
     rw [hanchor left,hanchor right]
     exact hprefixValues
    have hsourceRecord:(bT left).da=
      (bT right).da:=by
     rw [dE left,dE right,hsignatureValues]
    have hsourceWord:(bT left).aU=
      (bT right).aU:=by
     rw [dd left,dd right,hsignatureValues]
    have hsourceCode:(bT left).lW=(bT right).lW:=by
     simp only [c2.lW,Prod.mk.injEq]
     exact ⟨hsourcePrefix,hsourceRecord,hsourceWord,hparameter⟩
    have hanchors:=
     c2.lS
      (bT left) (bT right) hsourceCode
    apply Subtype.ext
    rw [←hanchor left,←hanchor right]
    exact hanchors
   have hparametersCard:parameters.card=(fibre lW).card:=by
    exact Finset.card_image_of_injOn hparameterInjective
   have hbaseCode:=(Finset.mem_filter.mp hbaseAnchor).2
   have hparametersSubset:(parameters:Set ℤ)⊆
     bI W.ar.eta.den W.X
      (bT dg).jc (bT dg).aU:=by
    intro t ht
    change t∈(fibre lW).image
     (fun k=> (bT k).gg) at ht
    rw [Finset.mem_image] at ht
    rcases ht with ⟨cF,hanchorFibre,rfl⟩
    have hanchorCode:=(Finset.mem_filter.mp hanchorFibre).2
    have hprefixValues:ak W cF.1=
      ak W dg.1:=by
     exact congrArg Prod.fst (hanchorCode.trans hbaseCode.symm)
    have hsignatureValues:cP cF=cP dg:=by
     exact congrArg Prod.snd (hanchorCode.trans hbaseCode.symm)
    have hsourcePrefix:ak W (bT cF).cF=
      ak W (bT dg).cF:=by
     rw [hanchor cF,hanchor dg]
     exact hprefixValues
    have hsourceRecord:(bT cF).da=
      (bT dg).da:=by
     rw [dE cF,dE dg,hsignatureValues]
    have hsourceBefore:=c2.k9 hQ
     (bT cF) (bT dg) hsourcePrefix hsourceRecord
    have hsourceWord:(bT cF).aU=
      (bT dg).aU:=by
     rw [dd cF,dd dg,hsignatureValues]
    have hbaseLine:(bT cF).je=
      (bT dg).je:=by
     simpa only [c2.je] using
      congrArg (bO W Z0) hsourcePrefix
    have hexitLine:(bT cF).jc=
      (bT dg).jc:=by
     simp only [c2.jc]
     rw [hbaseLine,hsourceBefore]
    have hadmissible:=(bT cF).nQ
    change (bT cF).gg∈
     bI W.ar.eta.den W.X
      (bT cF).jc (bT cF).aU at hadmissible
    rw [hexitLine,hsourceWord] at hadmissible
    exact hadmissible
   have hbaseWordPositive:(bT dg).aU.cb:=by
    have hmem:=hsignature dg
    rcases hmem with ⟨_e,_he,cu⟩
    rw [dd dg]
    exact cu.2.1
   have hfixedBase:=hfixed W.X (bT dg).jc
    (bT dg).aU hbaseWordPositive
     (bT dg).kt
   have hparameterBound:
     (bI W.ar.eta.den W.X
      (bT dg).jc
       (bT dg).aU).ncard<=2:=by
    have hreal:
      ((bI W.ar.eta.den W.X
       (bT dg).jc
        (bT dg).aU).ncard:ℝ)<=2:=
     hfixedBase.2.trans (by nlinarith [hsmall dg])
    exact_mod_cast hreal
   have hparametersLe:parameters.card<=
     (bI W.ar.eta.den W.X
      (bT dg).jc
       (bT dg).aU).ncard:=by
    have hsubsetFinset:parameters⊆hfixedBase.1.toFinset:=by
     intro t ht
     rw [Set.Finite.mem_toFinset]
     exact hparametersSubset ht
    simpa [Set.ncard_eq_toFinset_card _ hfixedBase.1] using
     Finset.card_le_card hsubsetFinset
   rw [←hparametersCard]
   exact hparametersLe.trans hparameterBound
 have hcardCover:(Finset.univ:Finset Anchor).card<=
   ∑ lW∈codes,(fibre lW).card:=
  (Finset.card_le_card hcover).trans Finset.card_biUnion_le
 have hsumBound:(∑ lW∈codes,(fibre lW).card)<=codes.card*2:=by
  calc
   (∑ lW∈codes,(fibre lW).card)<=∑ _code∈codes,2:=by
    exact Finset.sum_le_sum fun lW hcode=> hfibreCard lW hcode
   _=codes.card*2:=by simp
 have hanchorCard:(b2 W Z0).card=
   (Finset.univ:Finset Anchor).card:=by
  simp [Anchor]
 have hcodesCard:codes.card=
   (bf W Z0).card*
    (bN W Z0 bR).ncard:=by
  dsimp [codes]
  rw [Finset.card_product]
  simp only [signatures,Set.ncard_eq_toFinset_card _ hsignaturesFinite]
 calc
  (b2 W Z0).card=
    (Finset.univ:Finset Anchor).card:=hanchorCard
  _<=∑ lW∈codes,(fibre lW).card:=hcardCover
  _<=codes.card*2:=hsumBound
  _=(bf W Z0).card*
    (bN W Z0 bR).ncard*2:=by rw [hcodesCard]
theorem il
  (ad:br) (gap:dF ad.Q)
  (F:db) (hF:F.cW ad) (Z0:ℕ):
  ∀ᶠ L:ℕ in atTop,
   (bN (F.aG L) Z0 gap.bR).Finite/\
   ((bN (F.aG L) Z0 gap.bR).ncard:ℕ)<=
    (((F.aG L).m+1)*4*((F.aG L).m+1)*
      ((F.aG L).L+gap.bR+2))*
     (∑ r∈Finset.Icc 0 (F.aG L).m,
      (c0 (F.aG L) gap.bR).choose r):=by
 filter_upwards [cR ad gap F hF] with L hgap
 let W:=F.aG L
 let signatures:=bN W Z0 gap.bR
 let words:Set al:=
  {aU | aU.cb/\
   aU.span<=c0 W gap.bR/\aU.length<=W.m}
 have hsignatureMaps:Set.MapsTo
   (fun bG:cM=> (bG.da,bG.aU))
   signatures (cy W.m W.L gap.bR ×ˢ words):=by
  intro bG hsignature
  rcases hsignature with ⟨e,he,cu⟩
  rcases cu with
   ⟨dE,hwordPositive,line,aY,hdescribe,
    _hexterior,dd⟩
  have heAnchor:e.1∈W.bH:=he.1.1.1
  have hcontinuationSub:aY<+aE W e.1:=
   iB W Z0 e bG.da line
    aY hdescribe
  have hwordPrefix:bG.aU.IsPrefix aY:=by
   rw [dd]
   exact al.bX _ _
  have hwordSubActual:bG.aU<+aE W e.1:=
   hwordPrefix.sublist.trans hcontinuationSub
  have hlength:bG.aU.length<=W.m:=
   hwordSubActual.length_le.trans (dz W e.1)
  have hwordGap:∀ g∈bG.aU,g<=W.L+gap.bR+1:=by
   intro g hg
   have hgActual:g∈aE W e.1:=
    hwordSubActual.subset hg
   have hgRaw:g∈W.aI e.1:=
    List.mem_of_mem_drop hgActual
   simpa [W,F.du] using hgap e.1 heAnchor g hgRaw
  have hspan:bG.aU.span<=c0 W gap.bR:=by
   rw [dd]
   simpa [gW,c0,Nat.add_assoc] using
    al.eD aY
     (Nat.floor (W.af.d1*W.L))
     (W.L+gap.bR+1) (by
      intro g hg
      have hgActual:g∈aE W e.1:=
       hcontinuationSub.subset hg
      have hgRaw:g∈W.aI e.1:=
       List.mem_of_mem_drop hgActual
      simpa [W,F.du] using hgap e.1 heAnchor g hgRaw)
  exact ⟨dE,hwordPositive,hspan,hlength⟩
 have hrecordFinite:=
  (e1 W.m W.L gap.bR).1
 have hwordsFinite:words.Finite:=by
  apply (jP
   (c0 W gap.bR) W.m).subset
  intro aU dd
  exact dd
 have htargetFinite:
   (cy W.m W.L gap.bR ×ˢ words).Finite:=
  hrecordFinite.prod hwordsFinite
 have hsignatureImageFinite:
   ((fun bG:cM=>
     (bG.da,bG.aU)) '' signatures).Finite:=by
  apply htargetFinite.subset
  rintro _ ⟨bG,hsignature,rfl⟩
  exact hsignatureMaps hsignature
 have hencodeInjective:Function.Injective
   (fun bG:cM=>
    (bG.da,bG.aU)):=by
  intro a b h
  cases a
  cases b
  simp_all
 have hsignaturesFinite:signatures.Finite:=
  Set.Finite.of_finite_image hsignatureImageFinite hencodeInjective.injOn
 have hwordsCard:words.ncard<=
   ∑ r∈Finset.Icc 0 W.m,
    (c0 W gap.bR).choose r:=by
  have hfinset:=fu
   hwordsFinite.toFinset (c0 W gap.bR) W.m
   (by
    intro aU dd g hg
    have hw:aU∈words:=by
     simpa only [Set.Finite.mem_toFinset] using dd
    exact hw.1 g hg)
   (by
    intro aU dd
    have hw:aU∈words:=by
     simpa only [Set.Finite.mem_toFinset] using dd
    exact hw.2.1)
   (by
    intro aU dd
    have hw:aU∈words:=by
     simpa only [Set.Finite.mem_toFinset] using dd
    exact hw.2.2)
  simpa [Set.ncard_eq_toFinset_card words hwordsFinite] using hfinset
 have hsignatureCard:signatures.ncard<=
   (cy W.m W.L gap.bR).ncard*words.ncard:=by
  calc
   signatures.ncard=
     ((fun bG:cM=>
      (bG.da,bG.aU)) '' signatures).ncard:=by
    symm
    exact Set.ncard_image_of_injective _ hencodeInjective
   _<=(cy W.m W.L gap.bR ×ˢ words).ncard:=
    Set.ncard_le_ncard (by
     rintro _ ⟨bG,hsignature,rfl⟩
     exact hsignatureMaps hsignature) htargetFinite
   _=(cy W.m W.L gap.bR).ncard*words.ncard:=
    Set.ncard_prod
 refine ⟨hsignaturesFinite,?_⟩
 calc
  signatures.ncard<=
    (cy W.m W.L gap.bR).ncard*words.ncard:=
   hsignatureCard
  _<=(((W.m+1)*4*(W.m+1)*(W.L+gap.bR+2)))*
     (∑ r∈Finset.Icc 0 W.m,
      (c0 W gap.bR).choose r):=by
   exact Nat.mul_le_mul
    (e1 W.m W.L gap.bR).2
    hwordsCard
private theorem gA
  (ad:br) (gap:dF ad.Q)
  (F:db) (hF:F.cW ad) (Z0 L:ℕ)
  (hcutoff:4*ad.af.d1/ad.aC.cd< Z0)
  (hgap:∀ k:ℕ,k∈(F.aG L).bH->
   ∀ g∈(F.aG L).aI k,
    g<=L+gap.bR+1)
  (e:az) (he:ct (F.aG L) Z0 e):
  ∃ bG:cM,
   bG∈bN (F.aG L) Z0 gap.bR/\
   en (F.aG L) Z0 gap.bR e bG/\
   (F.aG L).af.d1*L< bG.aU.span/\
   (bG.aU.span:ℝ)<=
    ((F.aG L).af.d1+1)*L+(gap.bR+1)/\
   bG.aU.length<=(F.aG L).m:=by
 let W:=F.aG L
 rcases he.2.2.2 with
  ⟨line,aY,hactual,hexteriorTrajectory,hspanContinuation⟩
 rcases hactual with
  ⟨base,cE,aJ,fj,hbase,hsuffix,hbefore,hfirst,
   hlineExterior,hcontinuation⟩
 let da:=ap.bm W.ar.eta.den base aJ
 let aU:=gW W aY
 let bG:cM:=⟨da,aU⟩
 have heAnchor:e.1∈W.bH:=he.1.1.1
 have hactualPositive:=dM W e.1
 have hbeforePrefix:aJ.IsPrefix (aE W e.1):=by
  exact ⟨aY++fj,by simpa [List.append_assoc] using hsuffix.symm⟩
 have hcontinuationSub:aY<+aE W e.1:=by
  rw [hsuffix]
  exact (List.sublist_append_right aJ aY).trans
   (List.sublist_append_left (aJ++aY) fj)
 have hbeforePositive:aJ.cb:=by
  intro g hg
  exact hactualPositive g (hbeforePrefix.mem hg)
 have hcontinuationPositive:aY.cb:=by
  intro g hg
  exact hactualPositive g (hcontinuationSub.subset hg)
 have hbeforeLength:aJ.length<=W.m:=
  hbeforePrefix.length_le.trans (dz W e.1)
 have hbeforeGap:∀ g∈aJ,g<=W.L+gap.bR+1:=by
  intro g hg
  simpa [W,F.du] using hgap e.1 heAnchor g
   (List.mem_of_mem_drop (hbeforePrefix.subset hg))
 have hrecordValid:da.Valid W.m W.L gap.bR:=by
  apply ap.ng W.ar.eta.den W.m W.L
   gap.bR
  ·have hden:W.ar.eta.den=ad.Q:=by
    change (F.aG L).ar.eta.den=ad.Q
    rw [F.g6,hF.1]
   simpa [hden] using ad.kH
  ·exact hbefore
  ·exact hlineExterior
  ·exact hbeforeLength
  ·exact hbeforePositive
  ·exact hbeforeGap
 have hdescribe:ap.gX W Z0 e da line aY:=by
  refine ⟨base,cE,aJ,fj,hbase,hsuffix,hbefore,
   hcontinuation,hlineExterior,?_,rfl⟩
  intro r hr
  let state:=base.ah W.ar.eta.den (aJ.take r)
  have hstate:aZ W.ar.eta.den base
    (aJ.take r) state:=
   (cU _ _ _ _).2 rfl
  exact ⟨state,hstate,hfirst r hr state hstate⟩
 have hsignatureValid:en W Z0 gap.bR e bG:=by
  refine ⟨hrecordValid,?_,line,aY,hdescribe,
   hexteriorTrajectory,rfl⟩
  exact al.iI aY _ hcontinuationPositive
 have hmLower:ad.aC.cd*(L:ℝ)< (W.m:ℝ):=by
  have hs:W.s=Nat.floor (ad.aC.cd*(L:ℝ)):=by
   change (F.aG L).s=_
   rw [F.jY,hF.2.2.1]
  rw [aa.m,hs]
  simpa only [Nat.cast_add,Nat.cast_one] using
   (Nat.lt_floor_add_one (ad.aC.cd*(L:ℝ)))
 have hZpos:(0:ℝ)< Z0:=by
  have hquotPos:0<
    4*ad.af.d1/ad.aC.cd:=by
   have hGamma:0< ad.af.d1:=
    lt_trans (by norm_num) ad.af.lY
   exact div_pos (mul_pos (by norm_num) hGamma) ad.aC.fr
  exact hquotPos.trans hcutoff
 have hcoefficient:
   4*ad.af.d1< ad.aC.cd*(Z0:ℝ):=by
  have:=(div_lt_iff₀ ad.aC.fr).mp hcutoff
  simpa [mul_comm] using this
 have hscale:
   4*ad.af.d1*(L:ℝ)< (W.m:ℝ)*Z0:=by
  have hleft:
    4*ad.af.d1*(L:ℝ)<=
     (ad.aC.cd*(Z0:ℝ))*L:=by
   exact mul_le_mul_of_nonneg_right hcoefficient.le (Nat.cast_nonneg L)
  have hright:
    (ad.aC.cd*(Z0:ℝ))*L<
     (W.m:ℝ)*Z0:=by
   have:=mul_lt_mul_of_pos_right hmLower hZpos
   nlinarith
  exact hleft.trans_lt hright
 have hlarge:(W.m:ℝ)*Z0< W.a2 e:=by
  simpa only [Set.mem_ofPred_eq] using he.1.2
 have hcontinuationCross:
   W.af.d1*(L:ℝ)< (aY.span:ℝ):=by
  have hstruct:W.af=ad.af:=by
   change (F.aG L).af=ad.af
   rw [F.d9,hF.2.1]
  rw [hstruct]
  have hquarter:
    ad.af.d1*(L:ℝ)<
     (W.m:ℝ)*Z0/4:=by nlinarith
  have hdiv:(W.m:ℝ)*Z0/4< W.a2 e/4:=
   (div_lt_div_iff_of_pos_right (by norm_num:(0:ℝ)< 4)).2 hlarge
  exact hquarter.trans (hdiv.trans_le hspanContinuation)
 have hfloorCross:
   Nat.floor (W.af.d1*W.L)< aY.span:=by
  have hnonneg:0<=W.af.d1*(W.L:ℝ):=by
   have hGamma:0< W.af.d1:=
    lt_trans (by norm_num) W.af.lY
   positivity
  have hcross:W.af.d1*(W.L:ℝ)<
    (aY.span:ℝ):=by
   simpa [W,F.du] using hcontinuationCross
  exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hnonneg) hcross)
 have hwordLowerNat:
   Nat.floor (W.af.d1*W.L)< aU.span:=by
  exact al.ez _ _ hfloorCross
 have hwordLower:W.af.d1*(L:ℝ)< (aU.span:ℝ):=by
  have hlevel:W.L=L:=F.du L
  rw [←hlevel]
  have hnext:=Nat.lt_floor_add_one (W.af.d1*(W.L:ℝ))
  have hsucc:Nat.floor (W.af.d1*W.L)+1<=aU.span:=
   Nat.succ_le_iff.mpr hwordLowerNat
  exact hnext.trans_le (by exact_mod_cast hsucc)
 have hcontinuationGap:∀ g∈aY,g<=W.L+gap.bR+1:=by
  intro g hg
  simpa [W,F.du] using hgap e.1 heAnchor g
   (List.mem_of_mem_drop (hcontinuationSub.subset hg))
 have hwordUpperNat:aU.span<=
   Nat.floor (W.af.d1*W.L)+(W.L+gap.bR+1):=by
  exact al.eD aY _ _ hcontinuationGap
 have hwordUpper:(aU.span:ℝ)<=
   (W.af.d1+1)*L+(gap.bR+1):=by
  have hGamma:0< W.af.d1:=
   lt_trans (by norm_num) W.af.lY
  have hnonneg:0<=W.af.d1*(W.L:ℝ):=by positivity
  have hfloor:=Nat.floor_le hnonneg
  have hcast:(aU.span:ℝ)<=
    (Nat.floor (W.af.d1*W.L):ℝ)+
     ((W.L:ℝ)+gap.bR+1):=by
   exact_mod_cast hwordUpperNat
  rw [F.du] at hfloor hcast
  nlinarith
 have hwordLength:aU.length<=W.m:=by
  exact (al.it aY _).trans
   (hcontinuationSub.length_le.trans (dz W e.1))
 refine ⟨bG,⟨e,he,hsignatureValid⟩,hsignatureValid,
  ?_,hwordUpper,hwordLength⟩
 simpa [bG,W] using hwordLower
private def bj (ad:br)
  (gap:dF ad.Q) (L:ℕ):ℕ:=
 Nat.floor (ad.af.d1*(L:ℝ))+L+gap.bR+1
private def bk (ad:br)
  (gap:dF ad.Q) (L:ℕ):ℝ:=
 ((Nat.floor (ad.aC.cd*(L:ℝ))+2:ℕ):ℝ)/
  ((bj ad gap L+5:ℕ):ℝ)
private def dW (ad:br)
  (gap:dF ad.Q) (L:ℕ):ℝ:=
 if L=0 then 0 else
  |(((bj ad gap L+5:ℕ):ℝ)/(L:ℝ))*
     au (bk ad gap L)-
    bd ad.aC|+
   6*Real.log (((bj ad gap L+5:ℕ):ℝ))/
    ((L:ℝ)*Real.log 2)
private theorem jU
  (ad:br) (gap:dF ad.Q):
  Tendsto (dW ad gap) atTop (𝓝 0):=by
 let A:ℝ:=ad.af.d1+1
 have hGamma:0< ad.af.d1:=
  lt_trans (by norm_num) ad.af.lY
 have hA:0< A:=by dsimp [A];linarith
 have hA0:A≠0:=ne_of_gt hA
 have hnatTop:Tendsto (fun L:ℕ=> (L:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop
 have hgammaFloor:Tendsto
   (fun L:ℕ=>
    (Nat.floor (ad.af.d1*(L:ℝ)):ℝ)/(L:ℝ))
   atTop (𝓝 ad.af.d1):=by
  simpa using dr ad.af.d1 0
   hGamma (le_refl 0)
 have hconstDiv:Tendsto
   (fun L:ℕ=> ((gap.bR+6:ℕ):ℝ)/(L:ℝ))
   atTop (𝓝 0):=tendsto_const_nhds.div_atTop hnatTop
 have hcap:Tendsto
   (fun L:ℕ=>
    ((bj ad gap L+5:ℕ):ℝ)/(L:ℝ))
   atTop (𝓝 A):=by
  have hone:Tendsto (fun _:ℕ=> (1:ℝ)) atTop (𝓝 1):=
   tendsto_const_nhds
  have hsum:Tendsto
    (fun L:ℕ=>
     (Nat.floor (ad.af.d1*(L:ℝ)):ℝ)/
       (L:ℝ)+1+((gap.bR+6:ℕ):ℝ)/(L:ℝ))
    atTop (𝓝 A):=by
   simpa [A] using (hgammaFloor.add hone).add hconstDiv
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0:(L:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hL)
  dsimp [bj,A]
  push_cast
  field_simp [hL0]
  ring
 have hkFloor:Tendsto
   (fun L:ℕ=>
    (Nat.floor (ad.aC.cd*(L:ℝ)):ℝ)/(L:ℝ))
   atTop (𝓝 ad.aC.cd):=by
  simpa using dr ad.aC.cd 0
   ad.aC.fr (le_refl 0)
 have htwoDiv:Tendsto (fun L:ℕ=> (2:ℝ)/(L:ℝ))
   atTop (𝓝 0):=tendsto_const_nhds.div_atTop hnatTop
 have hnum:Tendsto
   (fun L:ℕ=>
    ((Nat.floor (ad.aC.cd*(L:ℝ))+2:ℕ):ℝ)/
     (L:ℝ))
   atTop (𝓝 ad.aC.cd):=by
  convert hkFloor.add htwoDiv using 1<;> simp [Nat.cast_add,add_div]
 have halpha:Tendsto (bk ad gap) atTop
   (𝓝 (ad.aC.cd/A)):=by
  have hquot:=hnum.div hcap hA0
  apply hquot.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0:(L:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hL)
  dsimp [bk]
  field_simp
 have hentropy:Tendsto
   (fun L=> au (bk ad gap L))
   atTop (𝓝 (au (ad.aC.cd/A))):=
  i0.continuousAt.tendsto.comp halpha
 have hmain:Tendsto
   (fun L:ℕ=>
    ((bj ad gap L+5:ℕ):ℝ)/(L:ℝ)*
     au (bk ad gap L))
   atTop (𝓝 (bd ad.aC)):=by
  have:=hcap.mul hentropy
  rw [bd,ad.c8]
  simpa only [A] using this
 have habs:Tendsto
   (fun L:ℕ=>
    |(((bj ad gap L+5:ℕ):ℝ)/(L:ℝ))*
      au (bk ad gap L)-
     bd ad.aC|)
   atTop (𝓝 0):=by
  have hconst:Tendsto
    (fun _:ℕ=> bd ad.aC)
    atTop (𝓝 (bd ad.aC)):=
   tendsto_const_nhds
  simpa using (hmain.sub hconst).abs
 have hcapNatTop:Tendsto
   (fun L:ℕ=> bj ad gap L+5) atTop atTop:=by
  exact Filter.tendsto_atTop_mono
   (fun L=> by dsimp [bj];omega)
   (tendsto_id:Tendsto (fun L:ℕ=> L) atTop atTop)
 have hcapRealTop:Tendsto
   (fun L:ℕ=> ((bj ad gap L+5:ℕ):ℝ))
   atTop atTop:=hnatTop.comp hcapNatTop
 have hlogOverCap:Tendsto
   (fun L:ℕ=>
    Real.log (((bj ad gap L+5:ℕ):ℝ))/
     (((bj ad gap L+5:ℕ):ℝ)))
   atTop (𝓝 0):=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hcapRealTop
 have hlogOverL:Tendsto
   (fun L:ℕ=>
    Real.log (((bj ad gap L+5:ℕ):ℝ))/
     (L:ℝ))
   atTop (𝓝 0):=by
  have hprod:=hlogOverCap.mul hcap
  have hprod':Tendsto
    (fun L:ℕ=>
     Real.log (((bj ad gap L+5:ℕ):ℝ))/
       (((bj ad gap L+5:ℕ):ℝ))*
      (((bj ad gap L+5:ℕ):ℝ)/(L:ℝ)))
    atTop (𝓝 0):=by simpa using hprod
  apply hprod'.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0:(L:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hL)
  have hcapPos:(0:ℝ)<
    ((bj ad gap L+5:ℕ):ℝ):=by positivity
  field_simp [hL0,ne_of_gt hcapPos]
 have hpoly:Tendsto
   (fun L:ℕ=>
    6*Real.log (((bj ad gap L+5:ℕ):ℝ))/
     ((L:ℝ)*Real.log 2))
   atTop (𝓝 0):=by
  have hlog2:Real.log 2≠0:=ne_of_gt (Real.log_pos (by norm_num))
  have hsimple:Tendsto
    (fun L:ℕ=>
     (6*(Real.log
      (((bj ad gap L+5:ℕ):ℝ))/
       (L:ℝ)))/Real.log 2)
    atTop (𝓝 0):=by
   simpa using (tendsto_const_nhds.mul hlogOverL).div_const (Real.log 2)
  apply hsimple.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0:(L:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hL)
  field_simp [hL0,hlog2]
 have hsum:Tendsto
   (fun L:ℕ=>
    |(((bj ad gap L+5:ℕ):ℝ)/(L:ℝ))*
      au (bk ad gap L)-
     bd ad.aC|+
    6*Real.log (((bj ad gap L+5:ℕ):ℝ))/
     ((L:ℝ)*Real.log 2))
   atTop (𝓝 0):=by simpa using habs.add hpoly
 apply hsum.congr'
 filter_upwards [eventually_ge_atTop 1] with L hL
 simp only [dW,Nat.ne_of_gt hL,if_false]
theorem nP (ad:br)
  (gap:dF ad.Q):
  ∃ CQ:ℝ,0< CQ/\∃ Zmin:ℕ,∀ Z0:ℕ,Zmin<=Z0->
   ∃ error:ℕ->ℝ,Tendsto error atTop (𝓝 0)/\
   ∀ F:db,F.cW ad->
    ∀ᶠ L:ℕ in atTop,
      (bN (F.aG L) Z0 gap.bR).Finite/\
      ((bN (F.aG L) Z0 gap.bR).ncard:ℝ)<=
      Real.rpow (F.aG L).X
       (bd (F.aG L).aC+error L)/\
     ∀ e:az,
      ct (F.aG L) Z0 e->
      ∃ bG:cM,
        bG∈bN (F.aG L) Z0 gap.bR/\
       (F.aG L).af.d1*L< bG.aU.span/\
       (bG.aU.span:ℝ)<=
        ((F.aG L).af.d1+1)*L+CQ/\
       bG.aU.length<=(F.aG L).m:=by
 classical
 let CQ:ℝ:=gap.bR+1
 let Zmin:=Nat.ceil
  (4*ad.af.d1/ad.aC.cd)+1
 refine ⟨CQ,by dsimp [CQ];positivity,Zmin,?_⟩
 intro Z0 hZ0
 refine ⟨dW ad gap,
  jU ad gap,?_⟩
 intro F hF
 have hcutoff:
   4*ad.af.d1/ad.aC.cd< (Z0:ℝ):=by
  have hceil:
    4*ad.af.d1/ad.aC.cd<=
     (Nat.ceil (4*ad.af.d1/
      ad.aC.cd):ℝ):=
   Nat.le_ceil _
  have hZcast:
    Nat.ceil (4*ad.af.d1/ad.aC.cd)+1<=
     Z0:=by simpa [Zmin] using hZ0
  exact hceil.trans_lt (by exact_mod_cast hZcast)
 filter_upwards [il ad gap F hF Z0,
  cR ad gap F hF,
  eventually_ge_atTop 1] with L hsignatureCount hgap hL
 let W:=F.aG L
 let H:=bj ad gap L
 let B:=H+5
 have hstruct:W.af=ad.af:=by
  change (F.aG L).af=ad.af
  rw [F.d9,hF.2.1]
 have hentropy:W.aC=ad.aC:=by
  change (F.aG L).aC=ad.aC
  rw [F.gO,hF.2.2.1]
 have hlevel:W.L=L:=F.du L
 have hm:W.m=
   Nat.floor (ad.aC.cd*(L:ℝ))+1:=by
  change (F.aG L).s+1=_
  rw [F.jY,hF.2.2.1]
 have hnumEq:W.m+1=
   Nat.floor (ad.aC.cd*(L:ℝ))+2:=by omega
 have hwordBound:c0 W gap.bR=H:=by
  simp only [c0,H,bj,hstruct,hlevel]
 have hGamma:0< ad.af.d1:=
  lt_trans (by norm_num) ad.af.lY
 have hkappaA:
   2*ad.aC.cd<=ad.af.d1+1:=by
  have hh:=ad.aC.kN
  rw [ad.c8] at hh
  have hA:0< ad.af.d1+1:=by linarith
  have:=(div_le_iff₀ hA).mp hh
  nlinarith
 have hkFloor:
   (Nat.floor (ad.aC.cd*(L:ℝ)):ℝ)<=
    ad.aC.cd*L:=by
  exact Nat.floor_le
   (mul_nonneg ad.aC.fr.le (Nat.cast_nonneg L))
 have hGammaFloor:
   ad.af.d1*(L:ℝ)-1<
    (Nat.floor (ad.af.d1*(L:ℝ)):ℝ):=by
  have:=Nat.lt_floor_add_one (ad.af.d1*(L:ℝ))
  linarith
 have htwice:2*((W.m+1:ℕ):ℝ)<=(B:ℝ):=by
  rw [hm]
  dsimp [B,H,bj]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hkappaA (Nat.cast_nonneg L)]
 have hB:2<=B:=by dsimp [B];omega
 have halphaPos:0< bk ad gap L:=by
  dsimp [bk,B,H]
  positivity
 have halphaHalf:bk ad gap L<=1/2:=by
  have hBpos:(0:ℝ)< B:=by positivity
  change
   (((Nat.floor (ad.aC.cd*(L:ℝ))+2:ℕ):ℝ)/
     (B:ℝ))<=1/2
  rw [←hnumEq]
  apply (div_le_iff₀ hBpos).2
  nlinarith
 have hr:((W.m+1:ℕ):ℝ)<=
   bk ad gap L*(B:ℝ):=by
  change ((W.m+1:ℕ):ℝ)<=
   ((((Nat.floor (ad.aC.cd*(L:ℝ))+2:ℕ):ℝ)/
    (B:ℝ))*(B:ℝ))
  rw [←hnumEq]
  have hB0:(B:ℝ)≠0:=by positivity
  field_simp [hB0]
  norm_num
 have hcomposition:=gH B (W.m+1)
  (bk ad gap L) hB halphaPos halphaHalf hr
 have hsumMono:
   (∑ r∈Finset.Icc 0 W.m,
     (c0 W gap.bR).choose r)<=
    ∑ r∈Finset.Icc 0 W.m,(B-1).choose r:=by
  apply Finset.sum_le_sum
  intro r hrmem
  apply Nat.choose_le_choose
  rw [hwordBound]
  dsimp [B]
  omega
 have hsumReal:
   ((∑ r∈Finset.Icc 0 W.m,
     (c0 W gap.bR).choose r:ℕ):ℝ)<=
    (B:ℝ)^2*Real.rpow 2
     ((B:ℝ)*au (bk ad gap L)):=by
  calc
   ((∑ r∈Finset.Icc 0 W.m,
     (c0 W gap.bR).choose r:ℕ):ℝ)<=
     ((∑ r∈Finset.Icc 0 W.m,(B-1).choose r:ℕ):ℝ):=by
    exact_mod_cast hsumMono
   _=((∑ q∈Finset.Icc 1 (W.m+1),
     (B-1).choose (q-1):ℕ):ℝ):=by
    rw [gY]
   _<=(B:ℝ)^2*Real.rpow 2
     ((B:ℝ)*au (bk ad gap L)):=by
    simpa only [Nat.add_sub_cancel] using hcomposition
 have hpolyNat:
   (W.m+1)*4*(W.m+1)*(W.L+gap.bR+2)<=
    B^4:=by
  have hmBReal:((W.m+1:ℕ):ℝ)<=(B:ℝ):=by
   nlinarith [htwice]
  have hmB:W.m+1<=B:=by exact_mod_cast hmBReal
  have hLB:W.L+gap.bR+2<=B:=by
   rw [hlevel]
   dsimp [B,H,bj]
   omega
  have hfourB:4<=B:=by dsimp [B];omega
  nlinarith [Nat.mul_le_mul hmB hmB,
   Nat.mul_le_mul hfourB hLB]
 have hcardReal:
   ((bN W Z0 gap.bR).ncard:ℝ)<=
    (B:ℝ)^6*Real.rpow 2
     ((B:ℝ)*au (bk ad gap L)):=by
  have hcount:=hsignatureCount.2
  change (bN W Z0 gap.bR).ncard<=_ at hcount
  have hcountReal:((bN W Z0 gap.bR).ncard:ℝ)<=
    (((W.m+1)*4*(W.m+1)*
     (W.L+gap.bR+2):ℕ):ℝ)*
     ((∑ r∈Finset.Icc 0 W.m,
      (c0 W gap.bR).choose r:ℕ):ℝ):=by
   exact_mod_cast hcount
  calc
   ((bN W Z0 gap.bR).ncard:ℝ)<=_:=hcountReal
   _<=((B:ℝ)^4)*
     ((B:ℝ)^2*Real.rpow 2
      ((B:ℝ)*au (bk ad gap L))):=by
    exact mul_le_mul (by exact_mod_cast hpolyNat) hsumReal
     (by positivity) (by positivity)
   _=(B:ℝ)^6*Real.rpow 2
     ((B:ℝ)*au (bk ad gap L)):=by ring
 have hcardTarget:
   ((bN W Z0 gap.bR).ncard:ℝ)<=
    Real.rpow W.X
     (bd W.aC+dW ad gap L):=by
  apply hcardReal.trans
  have hLpos:(0:ℝ)< L:=by exact_mod_cast hL
  have hL0:(L:ℝ)≠0:=ne_of_gt hLpos
  have hlog2pos:0< Real.log 2:=Real.log_pos (by norm_num)
  have hlog2:Real.log 2≠0:=ne_of_gt hlog2pos
  have hBreal:(0:ℝ)< B:=by positivity
  have hbase:(0:ℝ)< (W.X:ℝ):=by simp [aa.X,a4]
  have hrpowTwo:Real.rpow 2
    ((B:ℝ)*au (bk ad gap L))=
    Real.exp (Real.log 2*
     ((B:ℝ)*au (bk ad gap L))):=
   Real.rpow_def_of_pos (x:=2) (by norm_num) _
  have hrpowBase:Real.rpow (W.X:ℝ)
    (bd W.aC+dW ad gap L)=
    Real.exp (Real.log (W.X:ℝ)*
     (bd W.aC+
      dW ad gap L)):=
   Real.rpow_def_of_pos (x:=(W.X:ℝ)) hbase _
  rw [hrpowTwo,hrpowBase]
  have hpolyExp:(B:ℝ)^6=
    Real.exp (6*Real.log (B:ℝ)):=by
   calc
    (B:ℝ)^6=Real.exp (Real.log ((B:ℝ)^6)):=
     (Real.exp_log (pow_pos hBreal 6)).symm
    _=Real.exp (6*Real.log (B:ℝ)):=by
     rw [Real.log_pow]
     norm_num
  rw [hpolyExp,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hXcast:(W.X:ℝ)=(2:ℝ)^L:=by
   simp [aa.X,a4,hlevel]
  rw [hXcast,Real.log_pow,hentropy]
  have herror:dW ad gap L=
    |((B:ℝ)/(L:ℝ))*
      au (bk ad gap L)-
     bd ad.aC|+
     6*Real.log (B:ℝ)/((L:ℝ)*Real.log 2):=by
   simpa [B,H] using
    (show dW ad gap L=
     |(((bj ad gap L+5:ℕ):ℝ)/(L:ℝ))*
       au (bk ad gap L)-
      bd ad.aC|+
      6*Real.log
       (((bj ad gap L+5:ℕ):ℝ))/
       ((L:ℝ)*Real.log 2) by
      simp only [dW,Nat.ne_of_gt hL,if_false])
  rw [herror]
  have hmainLe:
    ((B:ℝ)/(L:ℝ))*
      au (bk ad gap L)<=
     bd ad.aC+
      |((B:ℝ)/(L:ℝ))*
       au (bk ad gap L)-
       bd ad.aC|:=by
   linarith [le_abs_self
    (((B:ℝ)/(L:ℝ))*
     au (bk ad gap L)-
     bd ad.aC)]
  have hscalePos:0< (L:ℝ)*Real.log 2:=mul_pos hLpos hlog2pos
  have hscaled:=mul_le_mul_of_nonneg_left hmainLe hscalePos.le
  have hpolyCancel:
    ((L:ℝ)*Real.log 2)*
      (6*Real.log (B:ℝ)/((L:ℝ)*Real.log 2))=
     6*Real.log (B:ℝ):=by field_simp [hL0,hlog2]
  have hentropyScale:
    Real.log 2*((B:ℝ)*
      au (bk ad gap L))=
     ((L:ℝ)*Real.log 2)*
      (((B:ℝ)/(L:ℝ))*
       au (bk ad gap L)):=by
   field_simp [hL0]
  calc
   6*Real.log (B:ℝ)+
     Real.log 2*((B:ℝ)*
      au (bk ad gap L))=
     ((L:ℝ)*Real.log 2)*
       (((B:ℝ)/(L:ℝ))*
        au (bk ad gap L))+
      ((L:ℝ)*Real.log 2)*
       (6*Real.log (B:ℝ)/((L:ℝ)*Real.log 2)):=by
    rw [hentropyScale,hpolyCancel]
    ring
   _<=((L:ℝ)*Real.log 2)*
       (bd ad.aC+
        |((B:ℝ)/(L:ℝ))*
          au (bk ad gap L)-
         bd ad.aC|)+
      ((L:ℝ)*Real.log 2)*
       (6*Real.log (B:ℝ)/((L:ℝ)*Real.log 2)):=
    add_le_add hscaled le_rfl
   _=((L:ℝ)*Real.log 2)*
     (bd ad.aC+
      (|((B:ℝ)/(L:ℝ))*
        au (bk ad gap L)-
       bd ad.aC|+
       6*Real.log (B:ℝ)/((L:ℝ)*Real.log 2))):=by ring
 refine ⟨hsignatureCount.1,?_,?_⟩
 ·simpa [W] using hcardTarget
 ·intro e he
  obtain ⟨bG,hmem,_hvalid,hlower,hupper,hlength⟩:=
   gA ad gap F hF Z0 L hcutoff hgap e he
  exact ⟨bG,hmem,by simpa [W] using hlower,
   by simpa [W,CQ] using hupper,by simpa [W] using hlength⟩
theorem eE (W:aa) (Z0:ℕ):
  bS W Z0⊆W.dB:=by
 intro e he
 exact he.1.1
theorem im (W:aa) (Z0:ℕ):
  bS W Z0⊆
   Set.prod (b2 W Z0:Set ℕ) W.bZ:=by
 classical
 intro e he
 refine ⟨?_,he.1.1.2⟩
 rw [Finset.mem_coe,b2,Finset.mem_filter]
 exact ⟨he.1.1.1,e.2,he⟩
private theorem fa
  (W:aa) (Z0:ℕ):
  aS
    (Set.prod (b2 W Z0:Set ℕ) W.bZ)=
   ((b2 W Z0).card:ℝ≥0∞)*
    ENNReal.ofReal (aK W):=by
 rw [aS]
 have hprod:
   (Measure.count.prod volume)
     (Set.prod (b2 W Z0:Set ℕ) W.bZ)=
    Measure.count (b2 W Z0:Set ℕ)*volume W.bZ:=
  MeasureTheory.Measure.prod_prod _ _
 rw [hprod]
 simp only [Measure.count_apply_finset,aa.bZ,
  ea,Real.volume_Icc,aK]
 congr 2
 ring
def cL (W:aa) (Z0:ℕ):ℝ:=
 eP W (bS W Z0)
  (eE W Z0)
private theorem mI (W:aa) (Z0:ℕ) (M:ℝ)
  (hM:0<=M)
  (hbound:∀ e∈bS W Z0,W.a2 e<=M):
  cL W Z0<=
   M*(b2 W Z0).card*aK W:=by
 have hmass:gN (bS W Z0) W.a2<=
   ENNReal.ofReal M*aS
    (Set.prod (b2 W Z0:Set ℕ) W.bZ):=by
  unfold gN
  calc
   (∫⁻ e in bS W Z0,ENNReal.ofReal (W.a2 e)
     ∂aS)<=
     ∫⁻ _e in bS W Z0,ENNReal.ofReal M
      ∂aS:=by
    apply setLIntegral_mono measurable_const
    intro e he
    exact ENNReal.ofReal_le_ofReal (hbound e he)
   _<=∫⁻ _e in
     Set.prod (b2 W Z0:Set ℕ) W.bZ,
     ENNReal.ofReal M ∂aS:=
    lintegral_mono_set (im W Z0)
   _=ENNReal.ofReal M*aS
     (Set.prod (b2 W Z0:Set ℕ) W.bZ):=
    setLIntegral_const _ _
 have hleftTop:gN (bS W Z0) W.a2≠⊤:=
  (eG W (bS W Z0)
   (eE W Z0)).n5
 have hlength:0<=aK W:=
  mul_nonneg W.af.la.le (Nat.cast_nonneg _)
 have hrightTop:
   ENNReal.ofReal M*aS
     (Set.prod (b2 W Z0:Set ℕ) W.bZ)≠⊤:=by
  rw [fa]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
   (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
 have hto:=(ENNReal.toReal_le_toReal hleftTop hrightTop).2 hmass
 change (gN (bS W Z0) W.a2).toReal<=_
 rw [fa] at hto
 simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hM,
  ENNReal.toReal_natCast,ENNReal.toReal_ofReal hlength,mul_assoc] using hto
private theorem gT
  (d1 Coff:ℝ) (hGamma:1< d1) (hCoff:0< Coff):
  ∀ᶠ L:ℕ in atTop,∀ n:ℕ,d1*(L:ℝ)< n->
   Coff*a4 L*(2:ℝ)^(-(n:ℤ))<=1:=by
 let d:ℝ:=d1-1
 let b:ℝ:=Real.log 2*d
 have hd:0< d:=by dsimp [d];linarith
 have hb:0< b:=mul_pos (Real.log_pos (by norm_num)) hd
 have hnatTop:Tendsto (fun L:ℕ=> (L:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop
 have hexpTop:Tendsto (fun L:ℕ=> Real.exp (b*(L:ℝ)))
   atTop atTop:=
  Real.tendsto_exp_atTop.comp
   (Filter.Tendsto.const_mul_atTop hb hnatTop)
 have hdecay:Tendsto
   (fun L:ℕ=> Coff/Real.exp (b*(L:ℝ))) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop hexpTop
 have hevent:∀ᶠ L:ℕ in atTop,
   Coff/Real.exp (b*(L:ℝ))<=1:=
  ((tendsto_order.1 hdecay).2 1 (by norm_num)).mono fun _ h=> h.le
 filter_upwards [hevent] with L hL
 intro n hn
 have hlog2:0< Real.log 2:=Real.log_pos (by norm_num)
 have hnPower:Real.exp (Real.log 2*(d1*(L:ℝ)))<=
   (2:ℝ)^n:=by
  rw [←Real.rpow_natCast,
   Real.rpow_def_of_pos (x:=(2:ℝ)) (by norm_num)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn.le hlog2.le)
 have hdenom:
   Real.exp (b*(L:ℝ))*(2:ℝ)^L=
    Real.exp (Real.log 2*(d1*(L:ℝ))):=by
  rw [←Real.rpow_natCast,
   Real.rpow_def_of_pos (x:=(2:ℝ)) (by norm_num),
   ←Real.exp_add]
  congr 1
  dsimp [b,d]
  ring
 have hdenomLe:Real.exp (b*(L:ℝ))*(2:ℝ)^L<=
   (2:ℝ)^n:=by rw [hdenom];exact hnPower
 have hpowL:(0:ℝ)< (2:ℝ)^L:=by positivity
 have hfraction:
   Coff*(2:ℝ)^L/(2:ℝ)^n<=
    Coff/Real.exp (b*(L:ℝ)):=by
  calc
   Coff*(2:ℝ)^L/(2:ℝ)^n<=
     Coff*(2:ℝ)^L/
      (Real.exp (b*(L:ℝ))*(2:ℝ)^L):=
    div_le_div_of_nonneg_left (by positivity)
     (mul_pos (Real.exp_pos _) hpowL) hdenomLe
   _=Coff/Real.exp (b*(L:ℝ)):=by
    field_simp [ne_of_gt hpowL,ne_of_gt (Real.exp_pos _)]
 calc
  Coff*a4 L*(2:ℝ)^(-(n:ℤ))=
    Coff*(2:ℝ)^L/(2:ℝ)^n:=by
   rw [zpow_neg,zpow_natCast]
   simp only [a4,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv]
  _<=Coff/Real.exp (b*(L:ℝ)):=hfraction
  _<=1:=hL
private theorem i8
  (ad:br) (gap:dF ad.Q):
  ∃ Zmin:ℕ,∀ Z0:ℕ,Zmin<=Z0->
   ∃ dx dD:ℕ->ℝ,
    Tendsto dx atTop (𝓝 0)/\
    Tendsto dD atTop (𝓝 0)/\
    ∀ F:db,F.cW ad->
     ∀ᶠ L:ℕ in atTop,
      ((b2 (F.aG L) Z0).card:ℝ)<=
       Real.rpow (F.aG L).X
         (aT (F.aG L).aC+dx L)*
        Real.rpow (F.aG L).X
         (bd (F.aG L).aC+dD L)*2:=by
 classical
 obtain ⟨Cline,Clock,hClock,hlocking⟩:=
  lh ad.Q ad.kH
 obtain ⟨Coff,hCoff,hfixed⟩:=
  mS ad.Q ad.kH
 obtain ⟨CQfirst,hCQfirst,hfirstExists⟩:=gd ad
 obtain ⟨CQexterior,hCQexterior,Zsecond,hsecond⟩:=
  nP ad gap
 let Zfirst:=Nat.ceil
  (2*ad.af.iv/ad.aC.cd)
 let Zexit:=Nat.ceil
  (4*ad.af.d1/ad.aC.cd)+1
 let Zmin:=max Zsecond (max Zfirst Zexit)
 refine ⟨Zmin,?_⟩
 intro Z0 hZ0
 have hZfirst:Zfirst<=Z0:=
  (le_max_left Zfirst Zexit).trans
   ((le_max_right Zsecond (max Zfirst Zexit)).trans hZ0)
 have hZsecond:Zsecond<=Z0:=
  (le_max_left Zsecond (max Zfirst Zexit)).trans hZ0
 have hZexit:Zexit<=Z0:=
  (le_max_right Zfirst Zexit).trans
   ((le_max_right Zsecond (max Zfirst Zexit)).trans hZ0)
 have hcutoff:
   4*ad.af.d1/ad.aC.cd< (Z0:ℝ):=by
  have hceil:4*ad.af.d1/ad.aC.cd<=
    (Nat.ceil (4*ad.af.d1/
     ad.aC.cd):ℝ):=Nat.le_ceil _
  have hsucc:Nat.ceil
    (4*ad.af.d1/ad.aC.cd)+1<=Z0:=by
   simpa only [Zexit] using hZexit
  exact hceil.trans_lt (by exact_mod_cast hsucc)
 obtain ⟨dx,hinitialError,hinitialCount⟩:=
  kM ad Z0 (by simpa only [Zfirst] using hZfirst)
 obtain ⟨dD,hexteriorError,hexteriorCount⟩:=
  hsecond Z0 hZsecond
 refine ⟨dx,dD,hinitialError,hexteriorError,?_⟩
 intro F hF
 have hfirstEvent:=hfirstExists Z0
  (by simpa only [Zfirst] using hZfirst) F hF
 have hinitialEvent:=hinitialCount F hF
 have hexteriorEvent:=hexteriorCount F hF
 have hgapEvent:=cR ad gap F hF
 have hGamma:1< ad.af.d1:=ad.af.lY
 have hparameterEvent:=gT
  ad.af.d1 Coff hGamma hCoff
 let lineSlack:ℝ:=ad.af.iv-2
 have hlineSlack:0< lineSlack:=by
  dsimp [lineSlack]
  linarith [ad.af.lf]
 have hnatTop:Tendsto (fun L:ℕ=> (L:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop
 have hlineTop:Tendsto (fun L:ℕ=> lineSlack*(L:ℝ))
   atTop atTop:=Filter.Tendsto.const_mul_atTop hlineSlack hnatTop
 have hlineEvent:∀ᶠ L:ℕ in atTop,
   (Cline:ℝ)< lineSlack*(L:ℝ):=
  hlineTop.eventually_gt_atTop Cline
 obtain ⟨Lpow,hpow⟩:=gn (gap.bR+2)
 have hgapScaleEvent:∀ᶠ L:ℕ in atTop,
   L+gap.bR+1<=a4 L:=by
  filter_upwards [eventually_ge_atTop (max Lpow 1)] with L hL
  have hLpow:Lpow<=L:=(le_max_left Lpow 1).trans hL
  have hLone:1<=L:=(le_max_right Lpow 1).trans hL
  have hlinear:L+gap.bR+1<=(gap.bR+2)*L^2:=by
   have hc:gap.bR+1<=(gap.bR+1)*L:=
    by simpa using Nat.mul_le_mul_left (gap.bR+1) hLone
   have hbase:L+gap.bR+1<=(gap.bR+2)*L:=by
    calc
     L+gap.bR+1=L+(gap.bR+1):=by omega
     _<=L+(gap.bR+1)*L:=Nat.add_le_add_left hc L
     _=(gap.bR+2)*L:=by ring
   have hsq:L<=L^2:=by
    calc
     L=L*1:=by simp
     _<=L*L:=Nat.mul_le_mul_left L hLone
     _=L^2:=by ring
   exact hbase.trans (Nat.mul_le_mul_left (gap.bR+2) hsq)
  exact hlinear.trans (hpow L hLpow).le
 filter_upwards [hfirstEvent,hinitialEvent,hexteriorEvent,hgapEvent,
  hparameterEvent,hlineEvent,hgapScaleEvent,eventually_ge_atTop 1]
   with L hfirstL hinitialL hexteriorL hgapL hparameterL hlineL
    hgapScale hL
 let W:=F.aG L
 have hden:W.ar.eta.den=ad.Q:=by
  change (F.aG L).ar.eta.den=ad.Q
  rw [F.g6,hF.1]
 have hQW:0< W.ar.eta.den:=by simpa [hden] using ad.kH
 have hstruct:W.af=ad.af:=by
  change (F.aG L).af=ad.af
  rw [F.d9,hF.2.1]
 have hentropy:W.aC=ad.aC:=by
  change (F.aG L).aC=ad.aC
  rw [F.gO,hF.2.2.1]
 have hlevel:W.L=L:=F.du L
 have hfrequency:1< aD W:=by
  unfold aD
  have hX:(1:ℝ)< W.X:=by
   rw [aa.X,hlevel,a4]
   exact_mod_cast (one_lt_pow₀ (by norm_num:1< (2:ℕ))
    (Nat.ne_of_gt hL))
  apply Real.one_lt_rpow hX
  rw [hstruct]
  linarith [ad.af.mi]
 let Anchor:={k//k∈b2 W Z0}
 have pairExists (k:Anchor):
   ∃ T:ℝ,ct W Z0 (k.1,T):=by
  have hk:=k.2
  change k.1∈W.bH.filter fun j=>
   ∃ T:ℝ,ct W Z0 (j,T) at hk
  rw [Finset.mem_filter] at hk
  exact hk.2
 let thresholdFor:Anchor->ℝ:=fun k=> Classical.choose (pairExists k)
 have thresholdSpec (k:Anchor):
   ct W Z0 (k.1,thresholdFor k):=
  Classical.choose_spec (pairExists k)
 have signatureExists (k:Anchor):
   ∃ bG:cM,
    bG∈bN W Z0 gap.bR/\
    en W Z0 gap.bR (k.1,thresholdFor k) bG/\
    W.af.d1*L< bG.aU.span/\
    (bG.aU.span:ℝ)<=
     (W.af.d1+1)*L+(gap.bR+1)/\
    bG.aU.length<=W.m:=by
  simpa only [W] using gA ad gap F hF Z0 L
   hcutoff hgapL (k.1,thresholdFor k) (thresholdSpec k)
 let cP:Anchor->cM:=fun k=>
  Classical.choose (signatureExists k)
 have signatureSpec (k:Anchor):
   cP k∈bN W Z0 gap.bR/\
   en W Z0 gap.bR (k.1,thresholdFor k)
    (cP k)/\
   W.af.d1*L< (cP k).aU.span/\
   ((cP k).aU.span:ℝ)<=
    (W.af.d1+1)*L+(gap.bR+1)/\
   (cP k).aU.length<=W.m:=
  Classical.choose_spec (signatureExists k)
 have highOfAnchor (k:Anchor):k.1∈bv W Z0:=by
  have hpair:=thresholdSpec k
  rw [bv,Finset.mem_filter]
  exact ⟨hpair.1.1.1,thresholdFor k,hpair.1.1.2,hpair.1.2⟩
 have primitiveAt (k:Anchor):
   eX W Z0 (ak W k.1):=by
  let p:=ak W k.1
  have hpMem:p∈bf W Z0:=by
   rw [bf,Finset.mem_image]
   exact ⟨k.1,highOfAnchor k,rfl⟩
  have hpLower:=hfirstL (k.1,thresholdFor k) (thresholdSpec k).1
  dsimp only at hpLower
  have hpLong:2*W.L+Cline< p.span:=by
   have hpReal:ad.af.iv*(L:ℝ)< (p.span:ℝ):=by
    have hpReal':=hpLower.1
    change W.af.iv*(W.L:ℝ)< (p.span:ℝ) at hpReal'
    rw [hstruct,hlevel] at hpReal'
    exact hpReal'
   have htarget:((2*W.L+Cline:ℕ):ℝ)< (p.span:ℝ):=by
    rw [hlevel]
    push_cast
    dsimp [lineSlack] at hlineL
    nlinarith
   exact_mod_cast htarget
  rcases hlocking W hden Z0 p hpMem hpLong (thresholdSpec k).2.1 with
   ⟨line,hoccurrence,ch,_hheight⟩
  exact ⟨line,hoccurrence,ch⟩
 have sourceExists (k:Anchor):
   ∃ source:c2 W Z0 (bO W Z0),
    source.cF=k.1/\source.da=(cP k).da/\
     source.aU=(cP k).aU:=by
  apply jo W Z0 gap.bR hQW hfrequency
   (k.1,thresholdFor k) (thresholdSpec k) (cP k)
   (signatureSpec k).2.1 (primitiveAt k)
  ·intro g hg
   simpa only [hlevel] using hgapL k.1 (thresholdSpec k).1.1.1 g hg
  ·simpa [aa.X,hlevel] using hgapScale
 let bT:Anchor->c2 W Z0 (bO W Z0):=
  fun k=> Classical.choose (sourceExists k)
 have sourceSpec (k:Anchor):
   (bT k).cF=k.1/\
   (bT k).da=(cP k).da/\
   (bT k).aU=(cP k).aU:=
  Classical.choose_spec (sourceExists k)
 have hsourceSmall (k:Anchor):
   Coff*W.X*(2:ℝ)^(-((bT k).aU.span:ℤ))<=1:=by
  have hlower:ad.af.d1*(L:ℝ)<
    (bT k).aU.span:=by
   rw [(sourceSpec k).2.2]
   simpa [hstruct] using (signatureSpec k).2.2.1
  have h:=hparameterL (bT k).aU.span hlower
  simpa [aa.X,hlevel] using h
 have hanchorNat:=i6 W Z0 gap.bR
  hQW Coff hCoff (by simpa [hden] using hfixed) hexteriorL.1
  bT cP
  (fun k=> (sourceSpec k).1)
  (fun k=> (signatureSpec k).1)
  (fun k=> (sourceSpec k).2.1)
  (fun k=> (sourceSpec k).2.2) hsourceSmall
 have hanchorReal:((b2 W Z0).card:ℝ)<=
   ((bf W Z0).card:ℝ)*
    ((bN W Z0 gap.bR).ncard:ℝ)*2:=by
  exact_mod_cast hanchorNat
 have hinitialW:((bf W Z0).card:ℝ)<=
   Real.rpow W.X
    (aT W.aC+dx L):=by
  simpa only [W] using hinitialL
 have hexteriorW:((bN W Z0 gap.bR).ncard:ℝ)<=
   Real.rpow W.X
    (bd W.aC+dD L):=by
  simpa only [W] using hexteriorL.2.1
 have hinitialNonneg:0<=Real.rpow W.X
   (aT W.aC+dx L):=
  Real.rpow_nonneg (by positivity) _
 calc
  ((b2 W Z0).card:ℝ)<=
    ((bf W Z0).card:ℝ)*
     ((bN W Z0 gap.bR).ncard:ℝ)*2:=hanchorReal
  _<=Real.rpow W.X
     (aT W.aC+dx L)*
    ((bN W Z0 gap.bR).ncard:ℝ)*2:=by
   exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hinitialW (by positivity)) (by norm_num)
  _<=Real.rpow W.X
     (aT W.aC+dx L)*
    Real.rpow W.X
     (bd W.aC+dD L)*2:=by
   exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexteriorW hinitialNonneg) (by norm_num)
theorem n6 (ad:br):
  ∃ Zmin:ℕ,∀ Z0:ℕ,Zmin<=Z0->
   ∀ F:db,F.cW ad->
   (fun L=>
    cL (F.aG L) Z0)=o[atTop]
    (fun L=>
     ((F.aG L).m:ℝ)*(F.aG L).X*
      aK (F.aG L)):=by
 classical
 obtain ⟨gap⟩:=fT ad.Q ad.kH
 obtain ⟨Zmin,hanchors⟩:=i8 ad gap
 refine ⟨Zmin,?_⟩
 intro Z0 hZ0 F hF
 obtain ⟨dx,dD,hinitialError,hexteriorError,
   hanchorCount⟩:=hanchors Z0 hZ0
 have hanchorEvent:=hanchorCount F hF
 have hgapEvent:=cR ad gap F hF
 let Δ:ℝ:=aT ad.aC
 let δext:ℝ:=bd ad.aC
 let margin:ℝ:=1-2*ad.af.rho-(Δ+δext)
 let d:ℝ:=margin/2
 have htotal:Δ+δext< 1-2*ad.af.rho:=by
  dsimp [Δ,δext,aT,bd]
  simpa only [ad.c8] using ad.aC.nm
 have hmargin:0< margin:=by dsimp [margin];linarith
 have hd:0< d:=by dsimp [d];linarith
 have herrorZero:Tendsto (fun L=> dx L+dD L)
   atTop (𝓝 0):=by simpa using hinitialError.add hexteriorError
 have herrorSmall:∀ᶠ L:ℕ in atTop,
   dx L+dD L<=d:=
  ((tendsto_order.1 herrorZero).2 d hd).mono fun _ h=> h.le
 have hnatTop:Tendsto (fun L:ℕ=> (L:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop
 let b:ℝ:=Real.log 2*d
 have hb:0< b:=mul_pos (Real.log_pos (by norm_num)) hd
 have hpolyExp:
   Tendsto (fun L:ℕ=> (L:ℝ)/Real.exp (b*(L:ℝ)))
    atTop (𝓝 0):=by
  have hlittle:=
   (isLittleO_pow_exp_pos_mul_atTop 1 hb).comp_tendsto hnatTop
  simpa only [Function.comp_apply,pow_one] using
   hlittle.tendsto_div_nhds_zero
 have hexpTop:Tendsto (fun L:ℕ=> Real.exp (b*(L:ℝ)))
   atTop atTop:=by
  exact Real.tendsto_exp_atTop.comp
   (Filter.Tendsto.const_mul_atTop hb hnatTop)
 have hconstExp:Tendsto
   (fun L:ℕ=> ((gap.bR:ℝ)+1)/
    Real.exp (b*(L:ℝ))) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop hexpTop
 have hbaseDecay:Tendsto
   (fun L:ℕ=> ((L:ℝ)+gap.bR+1)/
    Real.exp (b*(L:ℝ))) atTop (𝓝 0):=by
  simpa only [add_div,zero_add,add_assoc] using hpolyExp.add hconstExp
 have hdecayExp:Tendsto
   (fun L:ℕ=> 2*(((L:ℝ)+gap.bR+1)/
    Real.exp (b*(L:ℝ)))) atTop (𝓝 0):=by
  simpa using tendsto_const_nhds.mul hbaseDecay
 have hrpowExp:∀ L:ℕ,
   Real.rpow (a4 L) d=Real.exp (b*(L:ℝ)):=by
  intro L
  have hdyadic:(0:ℝ)< a4 L:=by
   rw [a4]
   positivity
  rw [Real.rpow_eq_pow,Real.rpow_def_of_pos
   (x:=(a4 L:ℝ)) (y:=d) hdyadic]
  simp only [a4,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  dsimp [b]
  congr 1
  ring
 have hdecay:Tendsto
   (fun L:ℕ=> 2*((L:ℝ)+gap.bR+1)/
    Real.rpow (a4 L) d) atTop (𝓝 0):=by
  apply hdecayExp.congr'
  filter_upwards with L
  rw [hrpowExp]
  simp only [div_eq_mul_inv,mul_assoc]
 apply IsLittleO.of_bound
 intro c hc
 have hdecayC:∀ᶠ L:ℕ in atTop,
   2*((L:ℝ)+gap.bR+1)/
     Real.rpow (a4 L) d<=c:=
  ((tendsto_order.1 hdecay).2 c hc).mono fun _ h=> h.le
 filter_upwards [hanchorEvent,hgapEvent,herrorSmall,hdecayC,
  eventually_ge_atTop 1]
   with L hanchor hgap herrorL hdecayL hL
 let W:=F.aG L
 let G:ℕ:=L+gap.bR+1
 have hWstruct:W.af=ad.af:=
  (F.d9 L).trans hF.2.1
 have hWentropy:W.aC=ad.aC:=
  (F.gO L).trans hF.2.2.1
 have hlevel:W.L=L:=F.du L
 have hX:W.X=a4 L:=by rw [aa.X,hlevel]
 have hXpos:0< (W.X:ℝ):=by
  rw [hX,a4]
  positivity
 have hXone:(1:ℝ)<=W.X:=by
  rw [hX,a4]
  exact_mod_cast (Left.one_le_pow_of_le (by norm_num:(1:ℕ)<=2) L)
 have hmnonneg:(0:ℝ)<=W.m:=by positivity
 have hGnonneg:(0:ℝ)<=G:=by positivity
 have hlengthNonneg:0<=aK W:=by
  unfold aK
  exact mul_nonneg W.af.la.le (Nat.cast_nonneg _)
 have hexcessBound:∀ e∈bS W Z0,
   W.a2 e<=(W.m:ℝ)*G:=by
  intro e he
  have hexcess:=W.eI e he.1.1
  have hsum:(W.aI e.1).sum<=
    (W.aI e.1).length*G:=by
   simpa [nsmul_eq_mul] using
    List.sum_le_card_nsmul (W.aI e.1) G
     (hgap e.1 he.1.1.1)
  have hlen:(W.aI e.1).length<=W.m:=
   ed W e.1
  have hspan:W.a5 e.1<=W.m*G:=by
   have hspanEq:(W.aI e.1).span=
     W.a5 e.1:=by
    unfold aa.aI aa.a5
    split<;> rfl
   rw [←hspanEq]
   exact hsum.trans (Nat.mul_le_mul_right G hlen)
  exact hexcess.trans (by exact_mod_cast hspan)
 have hmass:=mI W Z0 ((W.m:ℝ)*G)
  (mul_nonneg hmnonneg hGnonneg) hexcessBound
 have hanchorW:((b2 W Z0).card:ℝ)<=
   Real.rpow W.X (Δ+dx L)*
    Real.rpow W.X (δext+dD L)*2:=by
  simpa only [W,hWentropy,Δ,δext] using hanchor
 have hexponent:
   Δ+dx L+(δext+dD L)<=1-d:=by
  dsimp [d,margin] at herrorL ⊢
  nlinarith [ad.af.mi]
 have hrpowExponent:Real.rpow W.X
   (Δ+dx L+(δext+dD L))<=
   Real.rpow W.X (1-d):=
  Real.rpow_le_rpow_of_exponent_le hXone hexponent
 have hanchorFinal:((b2 W Z0).card:ℝ)<=
   2*(W.X/Real.rpow W.X d):=by
  calc
   ((b2 W Z0).card:ℝ)<=
     Real.rpow W.X (Δ+dx L)*
      Real.rpow W.X (δext+dD L)*2:=hanchorW
   _=2*(Real.rpow W.X (Δ+dx L)*
     Real.rpow W.X (δext+dD L)):=by ring
   _=2*Real.rpow W.X
     (Δ+dx L+(δext+dD L)):=by
    congr 1
    exact (Real.rpow_add hXpos _ _).symm
   _<=2*Real.rpow W.X (1-d):=by gcongr
   _=2*(W.X/Real.rpow W.X d):=by
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_sub hXpos 1 d,Real.rpow_one]
 have hdecayW:2*(G:ℝ)/Real.rpow W.X d<=c:=by
  rw [hX]
  simpa only [G,Nat.cast_add,Nat.cast_one] using hdecayL
 have hmassFinal:cL W Z0<=
   c*((W.m:ℝ)*W.X*aK W):=by
  calc
   cL W Z0<=
     ((W.m:ℝ)*G)*(b2 W Z0).card*
      aK W:=hmass
   _<=((W.m:ℝ)*G)*
     (2*(W.X/Real.rpow W.X d))*aK W:=by
    gcongr
   _=((W.m:ℝ)*W.X*aK W)*
     (2*(G:ℝ)/Real.rpow W.X d):=by ring
   _<=((W.m:ℝ)*W.X*aK W)*c:=by
    gcongr
   _=c*((W.m:ℝ)*W.X*aK W):=by ring
 have hmassNonneg:0<=cL W Z0:=by
  unfold cL eP e7.toReal
  exact ENNReal.toReal_nonneg
 simpa only [Real.norm_eq_abs,abs_of_nonneg hmassNonneg,
  abs_of_nonneg (mul_nonneg (mul_nonneg hmnonneg hXpos.le)
   hlengthNonneg),W] using hmassFinal
end Erdos260
noncomputable section
open Filter Set Topology
namespace Erdos260
def bo (W:aa):ℝ:=
 W.m*W.X*aK W
def lE (W:aa):ℝ:=
 ((W.s+1:ℕ):ℝ)*(W.L:ℝ)^2/(W.m*W.X)
def ks (W:aa) (Z0:ℕ):ℝ:=
 cv W Z0/bo W
def id (W:aa) (Z0:ℕ):ℝ:=
 cL W Z0/bo W
def ic (W:aa) (Z0:ℕ):ℝ:=
 cT W Z0/bo W
theorem mR (ad:br):
  ∃ Zmin:ℕ,∃ interiorBound:ℕ->ℝ,
   (∀ Z0,0<=interiorBound Z0)/\
   Tendsto interiorBound atTop (𝓝 0)/\
   ∀ F:db,F.cW ad->
    Tendsto (fun L=> lE (F.aG L)) atTop (𝓝 0)/\
    (∀ Z0,Zmin<=Z0->
     (fun L=> cv (F.aG L) Z0)=o[atTop]
      (fun L=> bo (F.aG L)))/\
    (∀ Z0,Zmin<=Z0->
     (fun L=> cL (F.aG L) Z0)=o[atTop]
      (fun L=> bo (F.aG L)))/\
    ∀ Z0,Zmin<=Z0->∀ᶠ L:ℕ in atTop,
     ic (F.aG L) Z0<=interiorBound Z0:=by
 obtain ⟨Zstrict,ηQ,hηQ_nonneg,hηQ_zero,hstrict⟩:=
  mm ad
 obtain ⟨Zoff,hoff⟩:=n6 ad
 let Zrare:=Nat.ceil
  (2*ad.af.iv/ad.aC.cd)
 let Zmin:=max Zstrict (max Zrare Zoff)
 refine ⟨Zmin,ηQ,hηQ_nonneg,hηQ_zero,?_⟩
 intro F hF
 refine ⟨?_,?_,?_,?_⟩
 ·have hlim:=
   tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num:(1:ℝ)< 2)
  convert hlim using 1
  funext L
  simp only [lE,aa.m,aa.X,
   a4,F.du,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
   Nat.cast_ofNat]
  have hm:(0:ℝ)< (F.aG L).s+1:=by positivity
  field_simp
 ·intro Z0 hZ0
  have hrare:Zrare<=Z0:=
   le_trans
    (le_trans (le_max_left Zrare Zoff)
     (le_max_right Zstrict (max Zrare Zoff))) hZ0
  simpa [bo] using
   (m4 ad Z0 hrare F hF)
 ·intro Z0 hZ0
  have hZoff:Zoff<=Z0:=
   le_trans
    (le_trans (le_max_right Zrare Zoff)
     (le_max_right Zstrict (max Zrare Zoff))) hZ0
  simpa [bo] using
   (hoff Z0 hZoff F hF)
 ·intro Z0 hZ0
  have hZstrict:Zstrict<=Z0:=
   le_trans (le_max_left Zstrict (max Zrare Zoff)) hZ0
  filter_upwards [hstrict Z0 hZstrict F hF,eventually_ge_atTop 1] with L hL hLpos
  obtain ⟨_refinement,hmass⟩:=hL
  have hnormalization:0< bo (F.aG L):=by
   rw [bo,aK,F.du]
   have hm:(0:ℝ)< (F.aG L).m:=by
    exact_mod_cast Nat.succ_pos (F.aG L).s
   have hX:(0:ℝ)< (F.aG L).X:=by
    exact_mod_cast pow_pos (by decide:0< (2:ℕ)) (F.aG L).L
   have hcI:0< (F.aG L).af.cI:=
    (F.aG L).af.la
   have hLreal:(0:ℝ)< L:=by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hLpos)
   positivity
  rw [ic,div_le_iff₀ hnormalization]
  simpa [bo,mul_assoc] using hmass
end Erdos260
noncomputable section
open Filter Set
open scoped BigOperators
namespace Erdos260
def fK (a:ℕ->ℕ) (n:ℕ):ℝ:=
 (a n:ℝ)/(2:ℝ)^a n
theorem mN:
  Summable (fun n:ℕ=> (n:ℝ)/(2:ℝ)^n):=by
 apply summable_of_ratio_norm_eventually_le (r:=(3:ℝ)/4) (by norm_num)
 filter_upwards [eventually_ge_atTop 2] with n hn
 have hterm:0<=(n:ℝ)/(2:ℝ)^n:=by positivity
 have htermSucc:
   0<=((n+1:ℕ):ℝ)/(2:ℝ)^(n+1):=by positivity
 simp only [Real.norm_eq_abs]
 rw [abs_of_nonneg htermSucc,abs_of_nonneg hterm]
 rw [pow_succ]
 field_simp
 have hnr:(2:ℝ)<=n:=by exact_mod_cast hn
 push_cast
 nlinarith
theorem kw (S:Set ℕ):
  Summable (aX S):=by
 apply mN.of_norm_bounded
 intro n
 have hbase:0<=(n:ℝ)/(2:ℝ)^n:=by positivity
 by_cases hn:n∈S
 ·simp [aX,hn]
 ·simp [aX,hn,hbase]
theorem h8 (a:ℕ->ℕ)
  (n:ℕ):
  fK a n=aX (Set.range a) (a n):=by
 simp [fK,aX]
theorem kD (a:ℕ->ℕ) (ha:StrictMono a):
  HasSum (aX (Set.range a))
   (∑' n:ℕ,fK a n):=by
 let f:=aX (Set.range a)
 have hzero:∀ x∉Set.range a,f x=0:=by
  intro x hx
  change aX (Set.range a) x=0
  rw [weightedSupportTerm_eq_digit]
  have hd:lx (Set.range a) x=0:=if_neg hx
  simp [hd]
 have hcomp:
   (fun n=> fK a n)=f ∘ a:=by
  funext n
  exact h8 a n
 have hsummableF:Summable f:=kw (Set.range a)
 have hsummableComp:Summable (f ∘ a):=
  (ha.injective.summable_iff hzero).2 hsummableF
 have hsum:HasSum (f ∘ a) (∑' n:ℕ,fK a n):=by
  have hs:Summable (fun n=> fK a n):=by
   rw [hcomp]
   exact hsummableComp
  exact hs.hasSum.congr_fun fun n=> (congrFun hcomp n).symm
 exact (ha.injective.hasSum_iff hzero).1 hsum
theorem kB (a:ℕ->ℕ) (ha:StrictMono a):
  (Set.range a).Infinite:=by
 exact Set.infinite_range_of_injective ha.injective
theorem g5 (a:ℕ->ℕ)
  (hgrowth:Tendsto (fun n=> (a n:ℝ)/(n+1)) atTop atTop)
  (c:ℝ) (hc:0< c):
  ∀ᶠ L:ℕ in atTop,
   (cs (Set.range a) (a4 L):ℝ)<
    c*a4 L:=by
 classical
 let M:ℝ:=8/c
 obtain ⟨N,hN⟩:=
  eventually_atTop.1 (hgrowth.eventually_gt_atTop M)
 have hscale:
   Tendsto (fun L:ℕ=> ((a4 L:ℕ):ℝ)) atTop atTop:=by
  simpa [a4] using
   (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)< 2))
 filter_upwards
   [hscale.eventually_gt_atTop (2*(N+1)/c)] with L hL
 let X:=a4 L
 let K:=N+Nat.ceil (c*X/4)
 have hsubset:
   ((Finset.Ioc X (2*X)).filter fun x=> x∈Set.range a)⊆
    (Finset.range K).image a:=by
  intro x hx
  simp only [Finset.mem_filter,Finset.mem_Ioc] at hx
  rcases hx.2 with ⟨n,rfl⟩
  have hnK:n< K:=by
   by_contra hnot
   have hKn:K<=n:=le_of_not_gt hnot
   have hNn:N<=n:=le_trans (Nat.le_add_right N _) hKn
   have hceiln:Nat.ceil (c*X/4)<=n:=by
    dsimp [K] at hKn
    omega
   have hratio:=hN n hNn
   have hnreal:c*X/4<=(n:ℝ):=by
    exact (Nat.le_ceil (c*X/4)).trans (by exact_mod_cast hceiln)
   have hn1pos:(0:ℝ)< (n:ℝ)+1:=by positivity
   have hmul:M*((n:ℝ)+1)< (a n:ℝ):=
    (lt_div_iff₀ hn1pos).mp (by simpa [Nat.cast_add,Nat.cast_one] using hratio)
   have h2X:(2:ℝ)*X< a n:=by
    dsimp [M] at hmul
    have hXnonneg:(0:ℝ)<=X:=by positivity
    field_simp [hc.ne'] at hmul ⊢
    nlinarith
   have hupper:(a n:ℝ)<=2*X:=by exact_mod_cast hx.1.2
   linarith
  simp only [Finset.mem_image,Finset.mem_range]
  exact ⟨n,hnK,rfl⟩
 have hcardNat:cs (Set.range a) X<=K:=by
  calc
   cs (Set.range a) X<=
     ((Finset.range K).image a).card:=Finset.card_le_card hsubset
   _<=(Finset.range K).card:=Finset.card_image_le
   _=K:=Finset.card_range K
 have hcardReal:
   (cs (Set.range a) X:ℝ)<=K:=by
  exact_mod_cast hcardNat
 have hceil:
   (Nat.ceil (c*X/4):ℝ)< c*X/4+1:=by
  exact Nat.ceil_lt_add_one (by positivity)
 have hlarge:(N:ℝ)+1< c*X/2:=by
  dsimp [X] at hL ⊢
  have hcross:=(div_lt_iff₀ hc).mp hL
  nlinarith
 dsimp [K] at hcardReal
 push_cast at hcardReal
 dsimp [X] at hcardReal hceil hlarge ⊢
 nlinarith
end Erdos260
noncomputable section
open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal
namespace Erdos260
def kL (W:aa) (Z0:ℕ):Prop:=
 W.ce Z0∪bs W Z0∪
   a1 W Z0∪bS W Z0=W.dB/\
  W.ce Z0∩bs W Z0=∅/\
  W.ce Z0∩a1 W Z0=∅/\
  W.ce Z0∩bS W Z0=∅/\
  bs W Z0∩a1 W Z0=∅/\
  bs W Z0∩bS W Z0=∅/\
  a1 W Z0∩bS W Z0=∅
def eY (W:aa) (Z0:ℕ):Prop:=
 ∀ e:az,e∈W.dO Z0->
  cf W Z0 (ak W e.1)->
   (bC W Z0 e\/ct W Z0 e)/\
   ¬ (bC W Z0 e/\ct W Z0 e)
local instance:Countable ac:=by
 let lW:ac->ℤ × ℤ × ℤ × ℤ:=fun line=>
  (line.A,line.C,line.H,line.K)
 exact (show Function.Injective lW from by
  intro line₁ line₂ h
  cases line₁
  cases line₂
  simp only [lW,Prod.mk.injEq] at h
  simp_all).countable
private theorem f0 {α β:Type*}
  [Countable α] [MeasurableSpace β] (f:β->ℝ) (hf:Measurable f)
  (P:α->Prop) (c:α->ℝ):
  MeasurableSet {x | ∃ a,P a/\f x<=c a}:=by
 classical
 rw [show {x | ∃ a,P a/\f x<=c a}=
   ⋃ a,if P a then {x | f x<=c a} else ∅ by
  ext x
  simp]
 exact MeasurableSet.iUnion fun a=> by
  by_cases ha:P a
  ·simpa [ha] using measurableSet_le hf measurable_const
  ·simp [ha]
private theorem dU
  (E:Set az)
  (hsection:∀ k:ℕ,MeasurableSet {T:ℝ | (k,T)∈E}):
  MeasurableSet E:=by
 rw [show E=⋃ k:ℕ,Set.prod {k} {T:ℝ | (k,T)∈E} by
  ext e
  rcases e with ⟨k,T⟩
  rw [Set.mem_iUnion]
  change (k,T)∈E↔
   ∃ i:ℕ,(k,T)∈Set.prod {i} {u:ℝ | (i,u)∈E}
  constructor
  ·intro h
   exact ⟨k,⟨by simp,h⟩⟩
  ·rintro ⟨i,hi⟩
   have hik:k=i:=hi.1
   subst i
   exact hi.2]
 exact MeasurableSet.iUnion fun k=>
  (MeasurableSet.singleton k).prod (hsection k)
theorem k6 (W:aa) (Z0:ℕ):
  MeasurableSet (W.ce Z0):=by
 exact W.fX.inter
  (measurableSet_le W.e8
   (measurable_const:Measurable
    (fun _:az=> (W.m:ℝ)*Z0)))
theorem gj (W:aa) (Z0:ℕ):
  MeasurableSet (W.dO Z0):=by
 exact W.fX.inter
  (measurableSet_lt
   (measurable_const:Measurable
    (fun _:az=> (W.m:ℝ)*Z0))
   W.e8)
private theorem fm
  (W:aa) (Z0 k:ℕ):
  MeasurableSet {T:ℝ | bC W Z0 (k,T)}:=by
 classical
 have hlargeSection:
   MeasurableSet {T:ℝ | (k,T)∈W.dO Z0}:=
  (gj W Z0).preimage measurable_prodMk_left
 let P:ac × al->Prop:=fun lg=>
  cJ W Z0 (k,0) lg.1 lg.2/\
   aO W.ar.eta.den lg.1 lg.2
 have hexists:MeasurableSet
   {T:ℝ | ∃ lg:ac × al,
    P lg/\W.a2 (k,T)/8<=(lg.2.span:ℝ)}:=by
  apply f0
  exact W.e8.comp measurable_prodMk_left |>.div_const 8
 by_cases hfreq:cf W Z0 (ak W k)
 ·have heq:{T:ℝ | bC W Z0 (k,T)}=
    {T | (k,T)∈W.dO Z0/\
     ∃ lg:ac × al,
      P lg/\W.a2 (k,T)/8<=(lg.2.span:ℝ)}:=by
   ext T
   change
    ((k,T)∈W.dO Z0/\
     cf W Z0 (ak W k)/\
     ∃ line bz,
      cJ W Z0 (k,T) line bz/\
      aO W.ar.eta.den line bz/\
      W.a2 (k,T)/8<=(bz.span:ℝ))↔_
   have hactual:∀ line bz,
     cJ W Z0 (k,T) line bz↔
      cJ W Z0 (k,0) line bz:=by
    intro line bz
    rfl
   simp only [hfreq,true_and,hactual,P]
   constructor<;> aesop
  rw [heq]
  exact hlargeSection.inter hexists
 ·have heq:{T:ℝ | bC W Z0 (k,T)}=∅:=by
   ext T
   constructor
   ·intro h
    exact (hfreq h.2.1).elim
   ·intro h
    exact h.elim
  rw [heq]
  exact MeasurableSet.empty
private theorem ii
  (W:aa) (Z0 k:ℕ):
  MeasurableSet {T:ℝ | ct W Z0 (k,T)}:=by
 classical
 have hlargeSection:
   MeasurableSet {T:ℝ | (k,T)∈W.dO Z0}:=
  (gj W Z0).preimage measurable_prodMk_left
 have hinteriorSection:
   MeasurableSet {T:ℝ | bC W Z0 (k,T)}:=
  fm W Z0 k
 let P:ac × al->Prop:=fun lg=>
  cK W Z0 (k,0) lg.1 lg.2/\
   dT W.ar.eta.den lg.1 lg.2
 have hexists:MeasurableSet
   {T:ℝ | ∃ lg:ac × al,
    P lg/\W.a2 (k,T)/4<=(lg.2.span:ℝ)}:=by
  apply f0
  exact W.e8.comp measurable_prodMk_left |>.div_const 4
 by_cases hfreq:cf W Z0 (ak W k)
 ·have heq:{T:ℝ | ct W Z0 (k,T)}=
    {T | (k,T)∈W.dO Z0/\
     ¬ bC W Z0 (k,T)/\
     ∃ lg:ac × al,
      P lg/\W.a2 (k,T)/4<=(lg.2.span:ℝ)}:=by
   ext T
   change
    ((k,T)∈W.dO Z0/\
     cf W Z0 (ak W k)/\
     ¬ bC W Z0 (k,T)/\
     ∃ line bz,
      cK W Z0 (k,T) line bz/\
      dT W.ar.eta.den line bz/\
      W.a2 (k,T)/4<=(bz.span:ℝ))↔_
   have hactual:∀ line bz,
     cK W Z0 (k,T) line bz↔
      cK W Z0 (k,0) line bz:=by
    intro line bz
    rfl
   simp only [hfreq,true_and,hactual,P]
   constructor<;> aesop
  rw [heq]
  convert (hlargeSection.inter hinteriorSection.compl).inter hexists using 1
  ext T
  simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_compl_iff]
  aesop
 ·have heq:{T:ℝ | ct W Z0 (k,T)}=∅:=by
   ext T
   constructor
   ·intro h
    exact (hfreq h.2.1).elim
   ·intro h
    exact h.elim
  rw [heq]
  exact MeasurableSet.empty
theorem kC (W:aa) (Z0:ℕ):
  MeasurableSet (bs W Z0):=by
 apply dU
 intro k
 have hlargeSection:
   MeasurableSet {T:ℝ | (k,T)∈W.dO Z0}:=
  (gj W Z0).preimage measurable_prodMk_left
 by_cases hrare:fU W Z0 (ak W k)
 ·simpa [bs,hrare] using hlargeSection
 ·have heq:{T:ℝ | (k,T)∈bs W Z0}=∅:=by
   ext T
   simp [bs,hrare]
  rw [heq]
  exact MeasurableSet.empty
theorem hV (W:aa) (Z0:ℕ):
  MeasurableSet (a1 W Z0):=by
 apply dU
 intro k
 exact fm W Z0 k
theorem kX (W:aa) (Z0:ℕ):
  MeasurableSet (bS W Z0):=by
 apply dU
 intro k
 exact ii W Z0 k
theorem kV {W:aa} {Z0:ℕ}
  (aj:a9 W Z0):
  d3 aj=gN (a1 W Z0) W.a2:=by
 unfold d3 gN
 apply setLIntegral_congr_fun (hV W Z0)
 intro e he
 apply congrArg ENNReal.ofReal
 have hsum:=aj.jW e he
 calc
  (∑ b∈(aj.blocks e.1).toFinset,
    aV (W.a2 e) (aj.blocks e.1) b)=
    ∑ b∈aj.jb e,aj.eA e b:=by
     rw [aj.kJ e he]
     apply Finset.sum_congr rfl
     intro b hb
     symm
     apply aj.mZ e he b
     simpa [aj.kJ e he] using hb
  _=W.a2 e:=hsum
private theorem gp
  (W:aa) (Z0:ℕ)
  (hdichotomy:eY W Z0):
  kL W Z0:=by
 unfold kL
 have hunion:
   W.ce Z0∪bs W Z0∪
     a1 W Z0∪bS W Z0=W.dB:=by
  apply Set.Subset.antisymm
  ·intro e he
   rcases he with (((hbounded | hrare) | cp) | hexterior)
   ·exact hbounded.1
   ·exact hrare.1.1
   ·exact cp.1.1
   ·exact hexterior.1.1
  ·intro e he
   by_cases hbounded:W.a2 e<=(W.m:ℝ)*Z0
   ·exact Or.inl (Or.inl (Or.inl ⟨he,hbounded⟩))
   ·have hlarge:e∈W.dO Z0:=
     ⟨he,lt_of_not_ge hbounded⟩
    by_cases hfrequent:
      cf W Z0 (ak W e.1)
    ·rcases (hdichotomy e hlarge hfrequent).1 with
      cp | hexterior
     ·exact Or.inl (Or.inr cp)
     ·exact Or.inr hexterior
    ·have hrarePrefix:
       fU W Z0 (ak W e.1):=by
      unfold fU
      change ¬ aD W<=
       eF W Z0 (ak W e.1) at hfrequent
      exact lt_of_not_ge hfrequent
     exact Or.inl (Or.inl (Or.inr ⟨hlarge,hrarePrefix⟩))
 refine ⟨hunion,?_,?_,?_,?_,?_,?_⟩
 ·apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hbounded:=he.1.2
  have hlarge:=he.2.1.2
  change W.a2 e<=(W.m:ℝ)*Z0 at hbounded
  change (W.m:ℝ)*Z0< W.a2 e at hlarge
  exact (not_lt_of_ge hbounded) hlarge
 ·apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hbounded:=he.1.2
  have hlarge:=he.2.1.2
  change W.a2 e<=(W.m:ℝ)*Z0 at hbounded
  change (W.m:ℝ)*Z0< W.a2 e at hlarge
  exact (not_lt_of_ge hbounded) hlarge
 ·apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hbounded:=he.1.2
  have hlarge:=he.2.1.2
  change W.a2 e<=(W.m:ℝ)*Z0 at hbounded
  change (W.m:ℝ)*Z0< W.a2 e at hlarge
  exact (not_lt_of_ge hbounded) hlarge
 ·apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hrare:=he.1.2
  have hfrequent:=he.2.2.1
  change (eF W Z0 (ak W e.1):ℝ)<
   aD W at hrare
  unfold cf at hfrequent
  exact (not_lt_of_ge hfrequent) hrare
 ·apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hrare:=he.1.2
  have hfrequent:=he.2.2.1
  change (eF W Z0 (ak W e.1):ℝ)<
   aD W at hrare
  unfold cf at hfrequent
  exact (not_lt_of_ge hfrequent) hrare
 ·apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  exact he.2.2.2.1 he.1
private theorem gP {E F:Set az}
  {eA:az->ℝ} (hF:MeasurableSet F)
  (hdisjoint:Disjoint E F):
  gN (E∪F) eA=gN E eA+gN F eA:=by
 unfold gN
 exact lintegral_union hF hdisjoint
theorem lI (W:aa) (Z0:ℕ)
  (hdichotomy:eY W Z0)
  (aj:a9 W Z0):
  kL W Z0/\MeasurableSet W.dB/\
  MeasurableSet (W.ce Z0)/\
  MeasurableSet (bs W Z0)/\
  MeasurableSet (a1 W Z0)/\
  MeasurableSet (bS W Z0)/\
  e7 W.dB W.a2/\
  gN W.dB W.a2=
   gN (W.ce Z0) W.a2+
   gN (bs W Z0) W.a2+
   d3 aj+
   gN (bS W Z0) W.a2/\
  d3 aj=gN (a1 W Z0) W.a2:=by
 have hpartition:=
  gp W Z0 hdichotomy
 have hpair:=W.fX
 have hbounded:=k6 W Z0
 have hrare:=kC W Z0
 have cp:=hV W Z0
 have hexterior:=kX W Z0
 have hrefined:=kV aj
 have hAB:Disjoint (W.ce Z0) (bs W Z0):=
  Set.disjoint_iff_inter_eq_empty.mpr hpartition.2.1
 have hAC:Disjoint (W.ce Z0) (a1 W Z0):=
  Set.disjoint_iff_inter_eq_empty.mpr hpartition.2.2.1
 have hAD:Disjoint (W.ce Z0) (bS W Z0):=
  Set.disjoint_iff_inter_eq_empty.mpr hpartition.2.2.2.1
 have hBC:Disjoint (bs W Z0) (a1 W Z0):=
  Set.disjoint_iff_inter_eq_empty.mpr hpartition.2.2.2.2.1
 have hBD:Disjoint (bs W Z0) (bS W Z0):=
  Set.disjoint_iff_inter_eq_empty.mpr hpartition.2.2.2.2.2.1
 have hCD:Disjoint (a1 W Z0) (bS W Z0):=
  Set.disjoint_iff_inter_eq_empty.mpr hpartition.2.2.2.2.2.2
 have hAB_C:
   Disjoint (W.ce Z0∪bs W Z0)
    (a1 W Z0):=by
  apply Set.disjoint_left.2
  intro e heAB heC
  rcases heAB with heA | heB
  ·exact Set.disjoint_left.1 hAC heA heC
  ·exact Set.disjoint_left.1 hBC heB heC
 have hABC_D:
   Disjoint
    (W.ce Z0∪bs W Z0∪a1 W Z0)
    (bS W Z0):=by
  apply Set.disjoint_left.2
  intro e heABC heD
  rcases heABC with (heA | heB) | heC
  ·exact Set.disjoint_left.1 hAD heA heD
  ·exact Set.disjoint_left.1 hBD heB heD
  ·exact Set.disjoint_left.1 hCD heC heD
 have hmass:
   gN W.dB W.a2=
    gN (W.ce Z0) W.a2+
    gN (bs W Z0) W.a2+
    d3 aj+
    gN (bS W Z0) W.a2:=by
  calc
   gN W.dB W.a2=
     gN
      (W.ce Z0∪bs W Z0∪
       a1 W Z0∪bS W Z0)
      W.a2:=congrArg (fun E=> gN E W.a2) hpartition.1.symm
   _=gN
       (W.ce Z0∪bs W Z0∪
        a1 W Z0) W.a2+
      gN (bS W Z0) W.a2:=
    gP hexterior hABC_D
   _=(gN (W.ce Z0∪bs W Z0) W.a2+
       gN (a1 W Z0) W.a2)+
      gN (bS W Z0) W.a2:=by
    rw [gP cp hAB_C]
   _=((gN (W.ce Z0) W.a2+
       gN (bs W Z0) W.a2)+
       gN (a1 W Z0) W.a2)+
      gN (bS W Z0) W.a2:=by
    rw [gP hrare hAB]
   _=gN (W.ce Z0) W.a2+
      gN (bs W Z0) W.a2+
      d3 aj+
      gN (bS W Z0) W.a2:=by
    rw [hrefined]
 exact ⟨hpartition,hpair,hbounded,hrare,cp,hexterior,
  ji W,hmass,hrefined⟩
private theorem fy (W:aa)
  (E:Set az) (hE:E⊆W.dB):
  0<=eP W E hE:=by
 change 0<=(eG W E hE).toReal
 exact e7.toReal_nonneg _
private theorem fx (W:aa)
  (E:Set az) (hE:E⊆W.dB):
  ENNReal.ofReal (eP W E hE)=gN E W.a2:=by
 change ENNReal.ofReal (eG W E hE).toReal=gN E W.a2
 exact e7.ofReal_toReal _
theorem iM (W:aa) (Z0:ℕ)
  (hdichotomy:eY W Z0)
  (aj:a9 W Z0):
  dJ W=
   dK W Z0+cv W Z0+
   cT W Z0+cL W Z0:=by
 obtain ⟨_,_,_,_,_,_,_,hmass,hrefined⟩:=
  lI W Z0 hdichotomy aj
 rw [hrefined] at hmass
 have htotal:0<=dJ W:=by
  change 0<=(ji W).toReal
  exact e7.toReal_nonneg _
 have hbounded:0<=dK W Z0:=by
  exact fy W (W.ce Z0)
   (d5 W Z0)
 have hrare:0<=cv W Z0:=by
  exact fy W (bs W Z0)
   (eu W Z0)
 have cp:0<=cT W Z0:=by
  exact fy W (a1 W Z0)
   (dn W Z0)
 have hexterior:0<=cL W Z0:=by
  exact fy W (bS W Z0)
   (eE W Z0)
 have hsum:0<=
   dK W Z0+cv W Z0+
   cT W Z0+cL W Z0:=by
  positivity
 have hbounded_ofReal:
   ENNReal.ofReal (dK W Z0)=
    gN (W.ce Z0) W.a2:=by
  unfold dK
  exact fx W (W.ce Z0)
   (d5 W Z0)
 have hrare_ofReal:
   ENNReal.ofReal (cv W Z0)=
    gN (bs W Z0) W.a2:=by
  unfold cv
  exact fx W (bs W Z0)
   (eu W Z0)
 have hinterior_ofReal:
   ENNReal.ofReal (cT W Z0)=
    gN (a1 W Z0) W.a2:=by
  unfold cT
  exact fx W (a1 W Z0)
   (dn W Z0)
 have hexterior_ofReal:
   ENNReal.ofReal (cL W Z0)=
    gN (bS W Z0) W.a2:=by
  unfold cL
  exact fx W (bS W Z0)
   (eE W Z0)
 apply (ENNReal.ofReal_eq_ofReal_iff htotal hsum).mp
 calc
  ENNReal.ofReal (dJ W)=
    gN W.dB W.a2:=ofReal_integratedExcess W
  _=gN (W.ce Z0) W.a2+
     gN (bs W Z0) W.a2+
     gN (a1 W Z0) W.a2+
     gN (bS W Z0) W.a2:=hmass
  _=ENNReal.ofReal
     (dK W Z0+cv W Z0+
      cT W Z0+cL W Z0):=by
   rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hbounded hrare) cp)
     hexterior,
    ENNReal.ofReal_add (add_nonneg hbounded hrare) cp,
    ENNReal.ofReal_add hbounded hrare,
    hbounded_ofReal,hrare_ofReal,hinterior_ofReal,hexterior_ofReal]
theorem oh (ad:br):
  ∀ θ:ℝ,0< θ->
   ∃ Z0:ℕ,∃ error:ℕ->ℝ,
    Tendsto error atTop (𝓝 0)/\
    ∀ F:db,F.cW ad->
     ∀ᶠ L:ℕ in atTop,∀ cstar:ℝ,
      cstar∈Set.Icc (0:ℝ) 1->
      (cs (F.aG L).ar.S
        (F.aG L).X:ℝ)<=cstar*(F.aG L).X->
      dJ (F.aG L)<=
       ((Z0:ℝ)*cstar+θ+error L)*
        bo (F.aG L):=by
 intro θ hθ
 obtain ⟨gap⟩:=fT ad.Q ad.kH
 obtain ⟨Zdichotomy,hdichotomy⟩:=n0 ad gap
 obtain ⟨Zuniform,interiorBound,hinterior_nonneg,hinterior_zero,
   huniform⟩:=mR ad
 obtain ⟨Zstrict,ηQ,hηQ_nonneg,hηQ_zero,hstrict⟩:=
  mm ad
 have hinterior_small:∀ᶠ Z:ℕ in atTop,interiorBound Z< θ/3:=
  (tendsto_order.1 hinterior_zero).2 _ (by linarith)
 obtain ⟨Zsmall,hZsmall⟩:=eventually_atTop.1 hinterior_small
 let Z0:=max Zsmall (max Zdichotomy (max Zuniform Zstrict))
 have hZsmall_le:Zsmall<=Z0:=le_max_left _ _
 have hZdichotomy:Zdichotomy<=Z0:=by
  exact le_trans (le_max_left _ _) (le_max_right _ _)
 have hZuniform:Zuniform<=Z0:=by
  exact le_trans
   (le_trans (le_max_left _ _) (le_max_right Zdichotomy _))
   (le_max_right Zsmall _)
 have hZstrict:Zstrict<=Z0:=by
  exact le_trans
   (le_trans (le_max_right _ _) (le_max_right Zdichotomy _))
   (le_max_right Zsmall _)
 have hbound_small:interiorBound Z0< θ/3:=
  hZsmall Z0 hZsmall_le
 refine ⟨Z0,(fun _:ℕ=> (0:ℝ)),tendsto_const_nhds,?_⟩
 intro F hF
 obtain ⟨_hboundary,hrare_all,hexterior_all,hinterior_all⟩:=
  huniform F hF
 have hrare_zero:
   Tendsto (fun L=> ks (F.aG L) Z0) atTop (𝓝 0):=by
  simpa [ks] using
   (hrare_all Z0 hZuniform).tendsto_div_nhds_zero
 have hexterior_zero:
   Tendsto (fun L=> id (F.aG L) Z0) atTop (𝓝 0):=by
  simpa [id] using
   (hexterior_all Z0 hZuniform).tendsto_div_nhds_zero
 have hrare_small:∀ᶠ L:ℕ in atTop,
   ks (F.aG L) Z0< θ/3:=
  (tendsto_order.1 hrare_zero).2 _ (by linarith)
 have hexterior_small:∀ᶠ L:ℕ in atTop,
   id (F.aG L) Z0< θ/3:=
  (tendsto_order.1 hexterior_zero).2 _ (by linarith)
 filter_upwards [hdichotomy Z0 hZdichotomy F hF,
   hstrict Z0 hZstrict F hF,
   hinterior_all Z0 hZuniform,
   hrare_small,hexterior_small,eventually_ge_atTop 1] with
   L hLdichotomy hLstrict hLinterior hLrare hLexterior hLpos
 intro cstar hcstar hsparse
 obtain ⟨aj,_hrefinement_bound⟩:=hLstrict
 have hnormalization:0< bo (F.aG L):=by
  rw [bo,aK,F.du]
  have hm:(0:ℝ)< (F.aG L).m:=by
   exact_mod_cast Nat.succ_pos (F.aG L).s
  have hX:(0:ℝ)< (F.aG L).X:=by
   exact_mod_cast pow_pos (by decide:0< (2:ℕ)) (F.aG L).L
  have hcI:0< (F.aG L).af.cI:=
   (F.aG L).af.la
  have hLreal:(0:ℝ)< L:=by
   exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hLpos)
  positivity
 have hrare_mass:cv (F.aG L) Z0<=
   (θ/3)*bo (F.aG L):=by
  have h:=mul_lt_mul_of_pos_right hLrare hnormalization
  simpa [ks,hnormalization.ne'] using h.le
 have hexterior_mass:cL (F.aG L) Z0<=
   (θ/3)*bo (F.aG L):=by
  have h:=mul_lt_mul_of_pos_right hLexterior hnormalization
  simpa [id,hnormalization.ne'] using h.le
 have hinterior_ratio:ic (F.aG L) Z0< θ/3:=
  lt_of_le_of_lt hLinterior hbound_small
 have hinterior_mass:cT (F.aG L) Z0<=
   (θ/3)*bo (F.aG L):=by
  have h:=mul_lt_mul_of_pos_right hinterior_ratio hnormalization
  simpa [ic,hnormalization.ne'] using h.le
 have hmoderate:dK (F.aG L) Z0<=
   ((Z0:ℝ)*cstar)*bo (F.aG L):=by
  simpa [bo,mul_assoc] using
   nX (F.aG L) Z0 cstar hcstar.1 hsparse
 have hexact:eY (F.aG L) Z0:=
  hLdichotomy
 rw [iM (F.aG L) Z0 hexact aj]
 calc
  dK (F.aG L) Z0+
     cv (F.aG L) Z0+
     cT (F.aG L) Z0+
     cL (F.aG L) Z0<=
    ((Z0:ℝ)*cstar)*bo (F.aG L)+
     (θ/3)*bo (F.aG L)+
     (θ/3)*bo (F.aG L)+
     (θ/3)*bo (F.aG L):=by
   gcongr
  _=((Z0:ℝ)*cstar+θ+(fun _:ℕ=> (0:ℝ)) L)*
     bo (F.aG L):=by ring
theorem nn:
  ∀ Q:ℕ,0< Q->
   ∃ cDensity:ℝ,0< cDensity/\
    ∀ S:Set ℕ,∀ η:ℚ,η.den=Q->S.Infinite->
     HasSum (aX S) (η:ℝ)->
     ∀ᶠ L:ℕ in atTop,
      cDensity*a4 L<=
       (cs S (a4 L):ℝ):=by
 intro Q hQ
 obtain ⟨p,aC,hstructural⟩:=jC
 obtain ⟨ε,cLower,deltaLower,hε,hcLower,hdeltaLower,
   L0,hpressure⟩:=nW Q hQ p aC hstructural
 let ad:br:=
  {Q:=Q
   kH:=hQ
   af:=p
   aC:=aC
   c8:=hstructural
   e4:=ε
   og:=hε}
 let θ:ℝ:=cLower/4
 have hθ:0< θ:=by
  dsimp [θ]
  positivity
 obtain ⟨Z0,error,herror,hupper⟩:=oh ad θ hθ
 let cDensity:ℝ:=
  min (1/2:ℝ)
   (min (deltaLower/2) (cLower/(8*((Z0:ℝ)+1))))
 have hcDensity:0< cDensity:=by
  dsimp [cDensity]
  apply lt_min
  ·norm_num
  ·apply lt_min
   ·linarith
   ·positivity
 have hcDensity_one:cDensity<=1:=by
  calc
   cDensity<=1/2:=min_le_left _ _
   _<=1:=by norm_num
 have hcDensity_delta:cDensity<=deltaLower:=by
  calc
   cDensity<=deltaLower/2:=
    le_trans (min_le_right _ _) (min_le_left _ _)
   _<=deltaLower:=by linarith
 have hcutoff:(Z0:ℝ)*cDensity< cLower/4:=by
  have hbound:cDensity<=cLower/(8*((Z0:ℝ)+1)):=
   le_trans (min_le_right _ _) (min_le_right _ _)
  have hZnonneg:(0:ℝ)<=Z0:=by positivity
  have hdenpos:0< 8*((Z0:ℝ)+1):=by positivity
  have hmul:(Z0:ℝ)*cDensity<=
    (Z0:ℝ)*(cLower/(8*((Z0:ℝ)+1))):=
   mul_le_mul_of_nonneg_left hbound hZnonneg
  have hratio:
    (Z0:ℝ)*(cLower/(8*((Z0:ℝ)+1)))<
     cLower/8:=by
   calc
    (Z0:ℝ)*(cLower/(8*((Z0:ℝ)+1)))=
      ((Z0:ℝ)*cLower)/(8*((Z0:ℝ)+1)):=by ring
    _< cLower/8:=by
     rw [div_lt_div_iff₀ hdenpos (by norm_num:(0:ℝ)< 8)]
     nlinarith
  exact lt_of_le_of_lt hmul (lt_trans hratio (by linarith))
 refine ⟨cDensity,hcDensity,?_⟩
 intro S η hη hSinfinite hsum
 let ar:bq:=
  bq.nB S η hSinfinite hsum
 let ag:bB ar.S:=
  kv ar.S ar.nS ar.positive
 let aG:ℕ->aa:=fun L=>
  {ar:=ar
   ag:=ag
   af:=p
   aC:=aC
   c8:=hstructural
   L:=L
   s:=Nat.floor (aC.cd*(L:ℝ))
   e4:=ε
   f5:=hε.le}
 let F:db:=
  {ar:=ar
   ag:=ag
   af:=p
   aC:=aC
   c8:=hstructural
   e4:=ε
   f5:=hε.le
   aG:=aG
   du:=by intro L;rfl
   g6:=by intro L;rfl
   jX:=by intro L n;rfl
   d9:=by intro L;rfl
   gO:=by intro L;rfl
   ok:=by intro L;rfl
   jY:=by intro L;rfl}
 have hmatches:F.cW ad:=by
  refine ⟨?_,rfl,rfl,rfl⟩
  simpa [F,ar,bq.nB] using hη
 have herrorSmall:∀ᶠ L:ℕ in atTop,error L< cLower/4:=
  (tendsto_order.1 herror).2 _ (by linarith)
 filter_upwards [hupper F hmatches,herrorSmall,
   eventually_ge_atTop L0,eventually_ge_atTop 1] with
   L hupperL herrorL hL0 hLpos
 by_contra hnot
 have hdeficit:
   (cs S (a4 L):ℝ)<
    cDensity*a4 L:=lt_of_not_ge hnot
 have hsparse:
   (cs (F.aG L).ar.S (F.aG L).X:ℝ)<=
    cDensity*(F.aG L).X:=by
  have hlt:
    (cs (F.aG L).ar.S (F.aG L).X:ℝ)<
     cDensity*(F.aG L).X:=by
   change
    (cs (d2 S) (a4 L):ℝ)<
     cDensity*a4 L
   simpa only [jD] using hdeficit
  exact hlt.le
 have hlower:=hpressure (F.aG L) cDensity
  (by simpa [F,aG,ar,bq.nB] using hη)
  (by rfl) (by rfl) (by rfl) (by rfl) hL0 hcDensity
  hcDensity_delta hsparse
 have hupperBound:=hupperL cDensity
  ⟨hcDensity.le,hcDensity_one⟩ hsparse
 have hnormalization:0< bo (F.aG L):=by
  rw [bo,aK,F.du]
  have hm:(0:ℝ)< (F.aG L).m:=by
   exact_mod_cast Nat.succ_pos (F.aG L).s
  have hX:(0:ℝ)< (F.aG L).X:=by
   exact_mod_cast pow_pos (by decide:0< (2:ℕ)) (F.aG L).L
  have hcI:0< (F.aG L).af.cI:=
   (F.aG L).af.la
  have hLreal:(0:ℝ)< L:=by exact_mod_cast hLpos
  positivity
 have hlower':cLower*bo (F.aG L)<=
   dJ (F.aG L):=by
  simpa [bo,mul_assoc] using hlower
 have hcoefficient:
   (Z0:ℝ)*cDensity+θ+error L< cLower:=by
  dsimp [θ]
  linarith
 have hstrictUpper:dJ (F.aG L)<
   cLower*bo (F.aG L):=
  lt_of_le_of_lt hupperBound
   (mul_lt_mul_of_pos_right hcoefficient hnormalization)
 exact (not_lt_of_ge hlower') hstrictUpper
theorem oa (a:ℕ->ℕ) (ha:StrictMono a)
  (hgrowth:Tendsto (fun n=> (a n:ℝ)/(n+1)) atTop atTop):
  Irrational (∑' n:ℕ,fK a n):=by
 by_contra hnot
 obtain ⟨η,hη⟩:=exists_rat_of_not_irrational hnot
 have hsum:
   HasSum (aX (Set.range a)) (η:ℝ):=by
  rw [←hη]
  exact kD a ha
 obtain ⟨cDensity,hcDensity,hmain⟩:=
  nn η.den (Rat.den_pos η)
 have hlower:=hmain (Set.range a) η rfl
  (kB a ha) hsum
 have hupper:=
  g5 a hgrowth cDensity hcDensity
 obtain ⟨L₁,hL₁⟩:=eventually_atTop.1 hlower
 obtain ⟨L₂,hL₂⟩:=eventually_atTop.1 hupper
 let L:=max L₁ L₂
 exact (not_lt_of_ge (hL₁ L (le_max_left _ _)))
  (hL₂ L (le_max_right _ _))
end Erdos260
theorem OMA.solution:type_of% @OMA.S_erdos_260.main:=by
 intro a ha hgrowth
 exact Erdos260.oa a ha hgrowth
