import OMAStatements.S_erdos_809
import Mathlib
namespace Erdos809
def ab {V K:Type*} (length:ℕ) [NeZero length]
  (G:SimpleGraph V) (C:G.EdgeLabeling K):Prop:=
 ∀ (v:Fin length->V),Function.Injective v->
  ∀ (h:∀ i:Fin length,G.Adj (v i) (v (i+1))),
   Function.Injective (fun i:Fin length=> C.get (v i) (v (i+1)) (h i))
theorem f2 {W V K:Type*} (length:ℕ) [NeZero length]
  {H:SimpleGraph W} {G:SimpleGraph V} (e:H ↪g G)
  (C:G.EdgeLabeling K) (hRainbow:ab length G C):
  ab length H (C.pullback e):=by
 intro q hq hAdj
 have hq':Function.Injective (fun i:Fin length=> e (q i)):=
  e.injective.comp hq
 have hAdj':∀ i:Fin length,G.Adj (e (q i)) (e (q (i+1))):=by
  intro i
  exact e.toHom.map_rel (hAdj i)
 have h:=hRainbow (fun i=> e (q i)) hq' hAdj'
 have hlabels (i:Fin length):
   (C.pullback e).get
     (q i) (q (i+1)) (hAdj i)=
    C.get (e (q i)) (e (q (i+1))) (hAdj' i):=by
  rfl
 simpa only [hlabels] using h
theorem ds {W V K:Type*} (length:ℕ) [NeZero length]
  (e:W ↪ V) (G:SimpleGraph V) (C:G.EdgeLabeling K)
  (hRainbow:ab length G C):
  ab length (G.comap e)
   (C.pullback (SimpleGraph.Embedding.comap e G)):=
 f2 length (SimpleGraph.Embedding.comap e G) C hRainbow
theorem mr {V:Type*} {length:ℕ} [NeZero length]
  (hlength:3<=length) (v:Fin length->V) (hv:Function.Injective v):
  Function.Injective (fun i:Fin length=> s(v i,v (i+1))):=by
 intro i j hij
 change s(v i,v (i+1))=s(v j,v (j+1)) at hij
 rcases Sym2.eq_iff.mp hij with h | h
 ·exact hv h.1
 ·have hi:i=j+1:=hv h.1
  have hj:i+1=j:=hv h.2
  have htwo:i+1+1=i:=by rw [hj,←hi]
  have h11:(1+1:Fin length)=0:=by
   have htwo':i+(1+1:Fin length)=i+0:=by
    simpa only [add_assoc,add_zero] using htwo
   exact add_left_cancel htwo'
  have hval:=congrArg Fin.val h11
  simp [Fin.val_add,Nat.mod_eq_of_lt (show 1< length by omega),
   Nat.mod_eq_of_lt (show 2< length by omega)] at hval
def l0 {V:Type*} {m:ℕ} [NeZero m]
  (G:SimpleGraph V) (e₁ e₂:G.edgeSet):Prop:=
 ∃ (v:Fin m->V) (_hv:Function.Injective v)
   (h:∀ i:Fin m,G.Adj (v i) (v (i+1)))
   (i j:Fin m),
  (⟨s(v i,v (i+1)),h i⟩:G.edgeSet)=e₁/\
   (⟨s(v j,v (j+1)),h j⟩:G.edgeSet)=e₂
theorem jx
  {V K:Type*} {m:ℕ} [NeZero m]
  (G:SimpleGraph V) (C:G.EdgeLabeling K)
  (hRainbow:ab m G C)
  {e₁ e₂:G.edgeSet} (hne:e₁≠e₂)
  (hcycle:l0 (m:=m) G e₁ e₂):C e₁≠C e₂:=by
 obtain ⟨v,hv,hAdj,i,j,hi,hj⟩:=hcycle
 have hij:i≠j:=by
  intro h
  exact hne (hi.symm.trans (h ▸ hj))
 have hci:C e₁=C.get (v i) (v (i+1)) (hAdj i):=by
  change C e₁=C ⟨s(v i,v (i+1)),hAdj i⟩
  exact congrArg C hi.symm
 have hcj:C e₂=C.get (v j) (v (j+1)) (hAdj j):=by
  change C e₂=C ⟨s(v j,v (j+1)),hAdj j⟩
  exact congrArg C hj.symm
 rw [hci,hcj]
 exact (hRainbow v hv hAdj).ne hij
def ix (n edges length colors:ℕ) [NeZero length]:Prop:=
 ∃ (G:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin colors)),
  edges<=Nat.card G.edgeSet/\ab length G C
noncomputable def bx (n edges length:ℕ) [NeZero length]:ℕ:=
 sInf {colors:ℕ | ix n edges length colors}
end Erdos809
namespace Erdos809
def d3 (n k:ℕ):Prop:=
 ∃ (G:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin k)),
  Nat.card G.edgeSet=n*n/4+1/\ab 7 G C
noncomputable def br (n:ℕ):ℕ:=
 sInf {k:ℕ | d3 n k}
def dD:Prop:=
 Filter.Tendsto
  (fun n:ℕ=> (br n:ℝ)/(n:ℝ)^2)
  Filter.atTop (nhds ((1:ℝ)/(8:ℝ)))
end Erdos809
namespace Erdos809
open Filter
theorem dx
  (V:ℕ->ℝ) (hV:∀ n,0<=V n):
  (∃ (v:ℝ) (φ:ℕ->ℕ),0< v/\StrictMono φ/\
   ∀ n,v<=V (φ n))\/
   Tendsto V atTop (nhds 0):=by
 by_cases hpositive:∃ v:ℝ,0< v/\∃ᶠ n:ℕ in atTop,v<=V n
 ·obtain ⟨v,hv,hfreq⟩:=hpositive
  obtain ⟨φ,hφ,hbound⟩:=extraction_of_frequently_atTop hfreq
  exact Or.inl ⟨v,φ,hv,hφ,hbound⟩
 ·right
  apply tendsto_order.mpr
  constructor
  ·intro a ha
   exact Eventually.of_forall (fun n=> ha.trans_le (hV n))
  ·intro a ha
   have hnot:¬ ∃ᶠ n:ℕ in atTop,a<=V n:=by
    intro hfreq
    exact hpositive ⟨a,ha,hfreq⟩
   have heventually:∀ᶠ n:ℕ in atTop,¬a<=V n:=
    not_frequently.mp hnot
   exact heventually.mono (fun n hn=> lt_of_not_ge hn)
theorem fo
  (V:ℕ->ℝ) (P:ℕ->Prop)
  (hV:∀ n,0<=V n)
  (hzero:∀ (φ:ℕ->ℕ),StrictMono φ->
   Tendsto (V ∘ φ) atTop (nhds 0)->
    ∀ᶠ n:ℕ in atTop,P (φ n))
  (hpositive:∀ (φ:ℕ->ℕ),StrictMono φ->
   ∀ v:ℝ,0< v->
    (∀ᶠ n:ℕ in atTop,v<=V (φ n))->
     ∀ᶠ n:ℕ in atTop,P (φ n)):
  ∀ᶠ n:ℕ in atTop,P n:=by
 by_contra hnot
 have hfrequently:∃ᶠ n:ℕ in atTop,¬P n:=
  not_eventually.mp hnot
 obtain ⟨φ,hφ,hbad⟩:=extraction_of_frequently_atTop hfrequently
 have hVφ:∀ n,0<=(V ∘ φ) n:=fun n=> hV (φ n)
 rcases dx
   (V ∘ φ) hVφ with ⟨v,ψ,hv,hψ,hbound⟩ | hzeroφ
 ·let θ:=φ ∘ ψ
  have hθ:StrictMono θ:=hφ.comp hψ
  have hθbound:∀ᶠ n:ℕ in atTop,v<=V (θ n):=
   Eventually.of_forall hbound
  obtain ⟨n,hn⟩:=(hpositive θ hθ v hv hθbound).exists
  exact hbad (ψ n) hn
 ·obtain ⟨n,hn⟩:=(hzero φ hφ hzeroφ).exists
  exact hbad n hn
theorem dy
  (colors:ℕ->ℕ) (V:ℕ->ℝ)
  (hV:∀ n,0<=V n)
  (hzero:∀ (φ:ℕ->ℕ),StrictMono φ->
   Tendsto (V ∘ φ) atTop (nhds 0)->
   ∀ ε:ℝ,0< ε->
    ∀ᶠ n:ℕ in atTop,
     1/8-ε<=(colors (φ n):ℝ)/(φ n:ℝ)^2)
  (hpositive:∀ (φ:ℕ->ℕ),StrictMono φ->
   ∀ v:ℝ,0< v->
    (∀ᶠ n:ℕ in atTop,v<=V (φ n))->
    ∀ ε:ℝ,0< ε->
     ∀ᶠ n:ℕ in atTop,
      1/8-ε<=(colors (φ n):ℝ)/(φ n:ℝ)^2):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ n:ℕ in atTop,
    1/8-ε<=(colors n:ℝ)/(n:ℝ)^2:=by
 intro ε hε
 apply fo V
  (fun n=> 1/8-ε<=(colors n:ℝ)/(n:ℝ)^2) hV
 ·intro φ hφ h0
  exact hzero φ hφ h0 ε hε
 ·intro φ hφ v hv hb
  exact hpositive φ hφ v hv hb ε hε
end Erdos809
namespace Erdos809
open Finset
variable {ι:Type*} [Fintype ι]
def degree (A:ι->ι->ℝ) (p:ι->ℝ) (i:ι):ℝ:=
 ∑ j,A i j*p j
def bi (A:ι->ι->ℝ) (p:ι->ℝ):ℝ:=
 ∑ i,p i*degree A p i
def ax (A:ι->ι->ℝ) (p:ι->ℝ):ℝ:=
 ∑ i,p i*(degree A p i-bi A p)^2
def bd (A:ι->ι->ℝ) (p:ι->ℝ) (γ:ℝ) (i:ι):ℝ:=
 p i*(1+γ*(degree A p i-bi A p))
noncomputable def aF (A:ι->ι->ℝ) (w:ι->ℝ):ℝ:=
 (∑ i,∑ j,A i j*w i*w j)/2
theorem m2 (A:ι->ι->ℝ) (p:ι->ℝ)
  (hp:∑ i,p i=1):
  (∑ i,p i*(degree A p i-bi A p))=0:=by
 calc
  (∑ i,p i*(degree A p i-bi A p))=
    bi A p-bi A p*(∑ i,p i):=by
     simp only [mul_sub,sum_sub_distrib,←sum_mul,bi]
     ring
  _=0:=by rw [hp];ring
theorem mi (A:ι->ι->ℝ) (p:ι->ℝ) (γ:ℝ)
  (hp:∑ i,p i=1):
  ∑ i,bd A p γ i=1:=by
 have hc:=m2 A p hp
 unfold bd
 calc
  (∑ i,p i*(1+γ*(degree A p i-bi A p)))=
    (∑ i,p i)+γ*(∑ i,p i*(degree A p i-bi A p)):=by
     rw [mul_sum,←sum_add_distrib]
     apply sum_congr rfl
     intro i hi
     ring
  _=1:=by rw [hp,hc];ring
theorem nt (A:ι->ι->ℝ) (p:ι->ℝ)
  (hA:∀ i j,0<=A i j) (hp:∀ i,0<=p i) (i:ι):
  0<=degree A p i:=by
 unfold degree
 exact sum_nonneg (fun j _=> mul_nonneg (hA i j) (hp j))
theorem nu (A:ι->ι->ℝ) (p:ι->ℝ)
  (hA:∀ i j,A i j<=1) (hp₀:∀ i,0<=p i)
  (hp₁:∑ i,p i=1) (i:ι):
  degree A p i<=1:=by
 calc
  degree A p i<=∑ j,p j:=by
   unfold degree
   apply sum_le_sum
   intro j hj
   nlinarith [mul_nonneg (sub_nonneg.mpr (hA i j)) (hp₀ j)]
  _=1:=hp₁
theorem mW (A:ι->ι->ℝ) (p:ι->ℝ)
  (hA:∀ i j,A i j<=1) (hp₀:∀ i,0<=p i)
  (hp₁:∑ i,p i=1):
  bi A p<=1:=by
 calc
  bi A p<=∑ i,p i:=by
   unfold bi
   apply sum_le_sum
   intro i hi
   nlinarith [mul_nonneg (hp₀ i)
    (sub_nonneg.mpr (nu A p hA hp₀ hp₁ i))]
  _=1:=hp₁
theorem mj (A:ι->ι->ℝ) (p:ι->ℝ) (γ:ℝ)
  (hA₀:∀ i j,0<=A i j) (hA₁:∀ i j,A i j<=1)
  (hp₀:∀ i,0< p i) (hp₁:∑ i,p i=1)
  (hγ₀:0<=γ) (hγ₁:γ< 1) (i:ι):
  0< bd A p γ i:=by
 have hD:=nt A p hA₀ (fun j=> le_of_lt (hp₀ j)) i
 have hμ:=mW A p hA₁ (fun j=> le_of_lt (hp₀ j)) hp₁
 have hfac:0< 1+γ*(degree A p i-bi A p):=by
  nlinarith [mul_nonneg hγ₀ hD,
   mul_nonneg hγ₀ (sub_nonneg.mpr hμ)]
 unfold bd
 exact mul_pos (hp₀ i) hfac
theorem ng (A:ι->ι->ℝ) (p:ι->ℝ)
  (hp:∑ i,p i=1):
  (∑ i,p i*(degree A p i-bi A p)*degree A p i)=
   ax A p:=by
 have hc:=m2 A p hp
 calc
  (∑ i,p i*(degree A p i-bi A p)*degree A p i)=
    ax A p+
     bi A p*(∑ i,p i*(degree A p i-bi A p)):=by
   unfold ax
   rw [mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro i hi
   ring
  _=ax A p:=by rw [hc];ring
def cK (A:ι->ι->ℝ) (p:ι->ℝ) (i:ι):ℝ:=
 p i*(degree A p i-bi A p)
theorem kz (A:ι->ι->ℝ) (p:ι->ℝ) (γ:ℝ)
  (hAsym:∀ i j,A i j=A j i):
  aF A (bd A p γ)=
   aF A p+γ*
    (∑ i,cK A p i*degree A p i)+
    γ^2/2*
     (∑ i,∑ j,A i j*cK A p i*cK A p j):=by
 let z:=cK A p
 have hw (i:ι):bd A p γ i=p i+γ*z i:=by
  simp only [bd,z,cK]
  ring
 have hcross:
   (∑ i,∑ j,A i j*p i*z j)=
    (∑ i,∑ j,A i j*z i*p j):=by
  calc
   (∑ i,∑ j,A i j*p i*z j)=
     ∑ j,∑ i,A i j*p i*z j:=by rw [sum_comm]
   _=∑ j,∑ i,A j i*z j*p i:=by
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    rw [hAsym i j]
    ring
   _=∑ i,∑ j,A i j*z i*p j:=rfl
 have hdegree:
   (∑ i,∑ j,A i j*z i*p j)=
    ∑ i,z i*degree A p i:=by
  apply sum_congr rfl
  intro i hi
  unfold degree
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  ring
 have hexpand:
   (∑ i,∑ j,A i j*(p i+γ*z i)*(p j+γ*z j))=
    (∑ i,∑ j,A i j*p i*p j)+
    γ*(∑ i,∑ j,A i j*z i*p j)+
    γ*(∑ i,∑ j,A i j*p i*z j)+
    γ^2*(∑ i,∑ j,A i j*z i*z j):=by
  calc
   _=∑ i,∑ j,
     (A i j*p i*p j+γ*(A i j*z i*p j)+
      γ*(A i j*p i*z j)+γ^2*(A i j*z i*z j)):=by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
   _=_:=by
    simp only [sum_add_distrib,mul_sum]
 unfold aF
 simp_rw [hw]
 rw [hexpand,hcross,hdegree]
 ring
theorem l3 (A:ι->ι->ℝ) (p:ι->ℝ)
  (hA₀:∀ i j,0<=A i j) (hA₁:∀ i j,A i j<=1)
  (hp₀:∀ i,0<=p i) (hp₁:∑ i,p i=1):
  -(ax A p)<=
   ∑ i,∑ j,A i j*cK A p i*cK A p j:=by
 let δ:ι->ℝ:=fun i=> degree A p i-bi A p
 have hpair (i j:ι):
   -(p i*p j*(δ i^2+δ j^2)/2)<=
    A i j*(p i*δ i)*(p j*δ j):=by
  have hs₁:0<=A i j*(δ i+δ j)^2:=
   mul_nonneg (hA₀ i j) (sq_nonneg _)
  have hs₂:0<=(1-A i j)*(δ i^2+δ j^2):=
   mul_nonneg (by linarith [hA₁ i j])
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hb:-(δ i^2+δ j^2)/2<=A i j*δ i*δ j:=by
   nlinarith [hs₁,hs₂]
  have hpij:0<=p i*p j:=mul_nonneg (hp₀ i) (hp₀ j)
  have hb':=mul_le_mul_of_nonneg_left hb hpij
  nlinarith [hb']
 have hleft:
   (∑ i,∑ j,p i*p j*δ i^2)=ax A p:=by
  calc
   _=∑ i,(p i*δ i^2)*(∑ j,p j):=by
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    ring
   _=ax A p:=by rw [hp₁];simp [ax,δ]
 have hright:
   (∑ i,∑ j,p i*p j*δ j^2)=ax A p:=by
  calc
   _=∑ j,∑ i,p i*p j*δ j^2:=by rw [sum_comm]
   _=∑ j,(p j*δ j^2)*(∑ i,p i):=by
    apply sum_congr rfl
    intro j hj
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
   _=ax A p:=by rw [hp₁];simp [ax,δ]
 have hhalf:
   (∑ i,∑ j,p i*p j*(δ i^2+δ j^2)/2)=
    ax A p:=by
  calc
   _=((∑ i,∑ j,p i*p j*δ i^2)+
     (∑ i,∑ j,p i*p j*δ j^2))/2:=by
    simp only [mul_add,add_div,sum_add_distrib,sum_div]
   _=ax A p:=by rw [hleft,hright];ring
 calc
  -(ax A p)=
    ∑ i,∑ j,-(p i*p j*(δ i^2+δ j^2)/2):=by
   rw [←hhalf]
   simp only [sum_neg_distrib]
  _<=∑ i,∑ j,A i j*(p i*δ i)*(p j*δ j):=by
   apply sum_le_sum
   intro i hi
   apply sum_le_sum
   intro j hj
   exact hpair i j
  _=∑ i,∑ j,A i j*cK A p i*cK A p j:=by
   simp [cK,δ]
theorem mh (A:ι->ι->ℝ) (p:ι->ℝ) (γ:ℝ)
  (hAsym:∀ i j,A i j=A j i)
  (hA₀:∀ i j,0<=A i j) (hA₁:∀ i j,A i j<=1)
  (hp₀:∀ i,0< p i) (hp₁:∑ i,p i=1)
  (hγ₀:0<=γ) (hγ₁:γ< 1):
  (∑ i,bd A p γ i=1)/\
   (∀ i,0< bd A p γ i)/\
   aF A (bd A p γ)>=
    aF A p+(γ-γ^2/2)*ax A p:=by
 refine ⟨mi A p γ hp₁,
  mj A p γ hA₀ hA₁ hp₀ hp₁ hγ₀ hγ₁,?_⟩
 rw [kz A p γ hAsym]
 have hm:(∑ i,cK A p i*degree A p i)=
   ax A p:=by
  simpa [cK,mul_assoc] using ng A p hp₁
 rw [hm]
 have he:=l3 A p hA₀ hA₁ (fun i=> le_of_lt (hp₀ i)) hp₁
 have hγsq:0<=γ^2/2:=by positivity
 nlinarith [mul_le_mul_of_nonneg_left he hγsq]
end Erdos809
namespace Erdos809
open Finset
variable {V ι:Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
def ag (w:V->ℝ) (S:Finset V):ℝ:=
 ∑ v∈S,w v
def cs (R:V->V->Prop) (C:Finset V):Prop:=
 ∀ x∈C,∀ y∈C,R x y
omit [Fintype V] in
theorem jK (R:V->V->Prop) (hR:Std.Symm R)
  (w:V->ℝ) (s:ℝ) (I U C:Finset V) (hIU:I⊆U)
  (hcross:∀ x∈I,∀ y∈U,R x y)
  (hC:cs R C)
  (hmax:∀ D:Finset V,cs R D->ag w D<=s)
  (hCmass:ag w C=s):
  ag w I+ag w U<=
   ag w (I∩C)+ag w (U∪C):=by
 have hpatch:cs R (I∪(C∩U)):=by
  intro x hx y hy
  rcases Finset.mem_union.mp hx with hxI | hxCU
  ·rcases Finset.mem_union.mp hy with hyI | hyCU
   ·exact hcross x hxI y (hIU hyI)
   ·exact hcross x hxI y (Finset.mem_inter.mp hyCU).2
  ·rcases Finset.mem_union.mp hy with hyI | hyCU
   ·exact hR.symm y x (hcross y hyI x (Finset.mem_inter.mp hxCU).2)
   ·exact hC x (Finset.mem_inter.mp hxCU).1 y (Finset.mem_inter.mp hyCU).1
 have hpatchMass:ag w (I∪(C∩U))<=s:=hmax _ hpatch
 have hinter:I∩(C∩U)=I∩C:=by
  ext x
  simp only [Finset.mem_inter]
  constructor
  ·rintro ⟨hxI,hxC,_⟩
   exact ⟨hxI,hxC⟩
  ·rintro ⟨hxI,hxC⟩
   exact ⟨hxI,hxC,hIU hxI⟩
 have hmod1:
   ag w (I∪(C∩U))+ag w (I∩C)=
    ag w I+ag w (C∩U):=by
  unfold ag
  simpa only [hinter] using
   (Finset.sum_union_inter (s₁:=I) (s₂:=C∩U) (f:=w))
 have hmod2:
   ag w (U∪C)+ag w (C∩U)=
    ag w U+ag w C:=by
  unfold ag
  simpa only [Finset.inter_comm U C] using
   (Finset.sum_union_inter (s₁:=U) (s₂:=C) (f:=w))
 linarith
theorem lE (R:V->V->Prop) (hR:Std.Symm R)
  (w:V->ℝ) (s:ℝ) (C:ι->Finset V) (F:Finset ι) (hF:F.Nonempty)
  (hclique:∀ i∈F,cs R (C i))
  (hmass:∀ i∈F,ag w (C i)=s)
  (hmax:∀ D:Finset V,cs R D->ag w D<=s):
  2*s<=ag w (F.inf C)+ag w (F.sup C):=by
 suffices h:∀ E:Finset ι,E.Nonempty->
   (∀ i∈E,cs R (C i))->
   (∀ i∈E,ag w (C i)=s)->
   2*s<=ag w (E.inf C)+ag w (E.sup C) from
  h F hF hclique hmass
 intro E
 induction E using Finset.induction_on with
 | empty=>
   intro hE
   simp at hE
 | @insert a E ha ih=>
   intro _ hcliqueE hmassE
   by_cases hE:E.Nonempty
   ·have hcliqueTail:∀ i∈E,cs R (C i):=by
     intro i hi
     exact hcliqueE i (Finset.mem_insert_of_mem hi)
    have hmassTail:∀ i∈E,ag w (C i)=s:=by
     intro i hi
     exact hmassE i (Finset.mem_insert_of_mem hi)
    have hIH:=ih hE hcliqueTail hmassTail
    have hIU:E.inf C⊆E.sup C:=by
     intro x hx
     obtain ⟨i,hi⟩:=hE.exists_mem
     exact Finset.mem_sup.mpr ⟨i,hi,(Finset.mem_inf.mp hx) i hi⟩
    have hcross:∀ x∈E.inf C,∀ y∈E.sup C,R x y:=by
     intro x hx y hy
     obtain ⟨i,hi,hyi⟩:=Finset.mem_sup.mp hy
     exact hcliqueTail i hi x ((Finset.mem_inf.mp hx) i hi) y hyi
    have hstep:=jK R hR w s (E.inf C) (E.sup C) (C a)
     hIU hcross (hcliqueE a (Finset.mem_insert_self a E)) hmax
     (hmassE a (Finset.mem_insert_self a E))
    have hresult:2*s<=
      ag w (E.inf C∩C a)+ag w (E.sup C∪C a):=by
     linarith
    simpa only [Finset.inf_insert,Finset.sup_insert,
     inf_eq_inter,sup_eq_union,Finset.inter_comm (C a) (E.inf C),
     Finset.union_comm (C a) (E.sup C)] using hresult
   ·have hnil:E=∅:=Finset.not_nonempty_iff_eq_empty.mp hE
    subst E
    have haMass:=hmassE a (Finset.mem_singleton_self a)
    simpa [Finset.insert_empty] using
     (show 2*s<=ag w (C a)+ag w (C a) by linarith)
end Erdos809
namespace Erdos809
open Finset
variable {V:Type*} [Fintype V]
noncomputable def av (x:V->ℝ):ℝ:=
 ∑ i:V,x i
def jE (A:V->V->Prop) (i j:V):Prop:=
 ∃ k,A i k/\A k j
def gP (A:V->V->Prop) (i j:V):Prop:=
 ∃ k l,A i k/\A k l/\A l j
def aq (A:V->V->Prop) (K:Finset V):Prop:=
 ∀ i∈K,∀ j∈K,jE A i j/\gP A i j
def fM (A:V->V->Prop) (i j:V):Prop:=
 jE A i j/\gP A i j
noncomputable def cE (A:V->V->Prop):Finset (Finset V):=
 by classical exact Finset.univ.filter (aq A)
@[simp] theorem mem_allJointCliques (A:V->V->Prop) (K:Finset V):
  K∈cE A↔aq A K:=by
 classical
 simp [cE]
noncomputable def iz (A:V->V->Prop) (x:V->ℝ) (s:ℝ):
  Finset (Finset V):=
 by classical exact (cE A).filter (fun K=> ag x K=s)
@[simp] theorem mem_tightJointCliques (A:V->V->Prop) (x:V->ℝ)
  (s:ℝ) (K:Finset V):
  K∈iz A x s↔aq A K/\ag x K=s:=by
 classical
 simp [iz]
omit [Fintype V] in
theorem lJ (A:V->V->Prop) (hA:Std.Symm A):
  Std.Symm (fM A):=by
 constructor
 intro i j hij
 rcases hij with ⟨⟨k,hik,hkj⟩,⟨l,m,hil,hlm,hmj⟩⟩
 exact ⟨⟨k,hA.symm k j hkj,hA.symm i k hik⟩,
  ⟨m,l,hA.symm m j hmj,hA.symm l m hlm,hA.symm i l hil⟩⟩
theorem my (A:V->V->Prop) (hA:Std.Symm A)
  [DecidableEq V] {ι:Type*} [DecidableEq ι]
  (x:V->ℝ) (s:ℝ) (C:ι->Finset V) (F:Finset ι) (hF:F.Nonempty)
  (hclique:∀ i∈F,aq A (C i))
  (hmass:∀ i∈F,ag x (C i)=s)
  (hcap:∀ K:Finset V,aq A K->ag x K<=s):
  2*s<=ag x (F.inf C)+ag x (F.sup C):=by
 apply lE (fM A) (lJ A hA)
  x s C F hF
 ·simpa only [cs,aq,fM] using hclique
 ·exact hmass
 ·intro K hK
  exact hcap K (by simpa only [cs,aq,fM] using hK)
theorem eO
  (A:V->V->Prop) (hA:Std.Symm A) [DecidableEq V]
  {ι:Type*} [DecidableEq ι]
  (x:V->ℝ) (hx:∀ i,0<=x i) (s:ℝ)
  (C:ι->Finset V) (F:Finset ι) (hF:F.Nonempty)
  (hclique:∀ i∈F,aq A (C i))
  (hmass:∀ i∈F,ag x (C i)=s)
  (hcap:∀ K:Finset V,aq A K->ag x K<=s)
  (hW:av x< 2*s):
  ∃ p:V,0< x p/\∀ i∈F,p∈C i:=by
 have hhajnal:=my A hA x s C F hF hclique hmass hcap
 have hU:ag x (F.sup C)<=av x:=by
  unfold ag av
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
   (fun i _ _=> hx i)
 have hI:0< ag x (F.inf C):=by linarith
 have hpos:∃ p∈F.inf C,0< x p:=
  (Finset.sum_pos_iff_of_nonneg (s:=F.inf C) (f:=x)
   (fun i _=> hx i)).mp hI
 obtain ⟨p,hp,hxp⟩:=hpos
 exact ⟨p,hxp,fun i hi=> (Finset.mem_inf.mp hp) i hi⟩
theorem fn
  (A:V->V->Prop) (hA:Std.Symm A) [DecidableEq V]
  (x:V->ℝ) (hx:∀ i,0<=x i) (s:ℝ)
  (hcap:∀ K:Finset V,aq A K->ag x K<=s)
  (hWpos:0< av x) (hW:av x< 2*s):
  ∃ p:V,0< x p/\
   ∀ K∈cE A,ag x K=s->p∈K:=by
 classical
 let T:=iz A x s
 by_cases hT:T.Nonempty
 ·have hclique:∀ K∈T,aq A (id K):=by
   intro K hK
   exact (mem_tightJointCliques A x s K).mp hK |>.1
  have hmass:∀ K∈T,ag x (id K)=s:=by
   intro K hK
   exact (mem_tightJointCliques A x s K).mp hK |>.2
  obtain ⟨p,hxp,hpT⟩:=
   eO A hA x hx s id T hT
    hclique hmass hcap hW
  refine ⟨p,hxp,?_⟩
  intro K hK heq
  exact hpT K ((mem_tightJointCliques A x s K).mpr
   ⟨(mem_allJointCliques A K).mp hK,heq⟩)
 ·have hpos:∃ p∈(Finset.univ:Finset V),0< x p:=
   (Finset.sum_pos_iff_of_nonneg (s:=Finset.univ) (f:=x)
    (fun i _=> hx i)).mp hWpos
  obtain ⟨p,_,hxp⟩:=hpos
  refine ⟨p,hxp,?_⟩
  intro K hK heq
  have hKT:K∈T:=(mem_tightJointCliques A x s K).mpr
   ⟨(mem_allJointCliques A K).mp hK,heq⟩
  exact False.elim (hT ⟨K,hKT⟩)
noncomputable def ao (A:V->V->Prop) (x:V->ℝ) (i:V):ℝ:=
 by classical exact ∑ j:V,if A i j then x j else 0
noncomputable def a9 (A:V->V->Prop) (i j:V):ℝ:=
 by classical exact if A i j then 1 else 0
omit [Fintype V] in
theorem gV (A:V->V->Prop) (hA:Std.Symm A):
  ∀ i j,a9 A i j=a9 A j i:=by
 intro i j
 classical
 by_cases hij:A i j
 ·have hji:=hA.symm i j hij
  simp [a9,hij,hji]
 ·have hji:¬ A j i:=by
   intro h
   exact hij (hA.symm j i h)
  simp [a9,hij,hji]
theorem cJ (A:V->V->Prop) (x:V->ℝ) (i:V):
  degree (a9 A) x i=ao A x i:=by
 classical
 unfold degree ao
 apply Finset.sum_congr rfl
 intro j _
 by_cases hij:A i j<;> simp [a9,hij]
noncomputable def ah (A:V->V->Prop) (x:V->ℝ):ℝ:=
 (1/2:ℝ)*∑ i:V,x i*ao A x i
theorem c0 (A:V->V->Prop) (x:V->ℝ):
  aF (a9 A) x=ah A x:=by
 classical
 have hsum:(∑ i:V,∑ j:V,a9 A i j*x i*x j)=
   ∑ i:V,x i*degree (a9 A) x i:=by
  apply Finset.sum_congr rfl
  intro i _
  unfold degree
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring
 unfold aF ah
 rw [hsum]
 simp_rw [cJ]
 ring
noncomputable def aG (A:V->V->Prop) (s:ℝ) (x:V->ℝ):ℝ:=
 ah A x-(s^2+(av x-s)^2)/2
theorem kW (A:V->V->Prop) (x:V->ℝ)
  (hx:∀ i,0<=x i) (p:V):
  ao A x p<=av x:=by
 classical
 unfold ao av
 apply Finset.sum_le_sum
 intro j _
 by_cases hpj:A p j
 ·simp [hpj]
 ·simpa [hpj] using hx j
theorem dR (A:V->V->Prop) (x:V->ℝ)
  (hx:∀ i,0<=x i):
  ah A x<=av x^2/2:=by
 have hsum:(∑ i:V,x i*ao A x i)<=
   ∑ i:V,x i*av x:=by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (kW A x hx i) (hx i)
 have hsum':(∑ i:V,x i*av x)=av x^2:=by
  rw [←Finset.sum_mul]
  simp only [av,pow_two]
 unfold ah
 rw [hsum'] at hsum
 linarith
theorem jy (A:V->V->Prop) (x:V->ℝ)
  (hx:∀ i,0<=x i) (s:ℝ):
  aG A s x<=s*(av x-s):=by
 have hQ:=dR A x hx
 unfold aG
 nlinarith
theorem cB (A:V->V->Prop) (x:V->ℝ)
  (hx:∀ i,0<=x i) (s:ℝ) (hs:0< s)
  (hdefect:0< aG A s x):
  s< av x:=by
 have h:=jy A x hx s
 nlinarith
theorem go (A:V->V->Prop) (x:V->ℝ)
  (hx:∀ i,0<=x i) (s:ℝ)
  (hdegree:∀ i,ao A x i<=s):
  2*ah A x<=s*av x:=by
 have hsum:(∑ i:V,x i*ao A x i)<=
   ∑ i:V,x i*s:=by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hdegree i) (hx i)
 have hsum':(∑ i:V,x i*s)=s*av x:=by
  rw [←Finset.sum_mul]
  simp only [av]
  ring
 unfold ah
 rw [hsum'] at hsum
 linarith
theorem fh
  (A:V->V->Prop) (x:V->ℝ) (hx:∀ i,0<=x i)
  (s:ℝ) (hs:0< s) (hdefect:0< aG A s x)
  (hdegree:∀ i,ao A x i<=s):
  av x< 2*s:=by
 have hW:=cB A x hx s hs hdefect
 have hQ:=go A x hx s hdegree
 unfold aG at hdefect
 nlinarith
theorem gx
  (A:V->V->Prop) (x:V->ℝ) (hx:∀ i,0<=x i)
  (s:ℝ) (hs:0< s) (hdefect:0< aG A s x)
  (hdegree:∀ i,ao A x i<=s) (p:V)
  (hstationary:
   2*ah A x-(av x-s)*av x<=
    s*(ao A x p-(av x-s))):False:=by
 have hW:=cB A x hx s hs hdefect
 have hp:=hdegree p
 unfold aG at hdefect
 nlinarith
noncomputable def dv (A:V->V->Prop) (x:V->ℝ) (p:V):
  Finset V:=
 by classical exact Finset.univ.filter (fun i=> 0< x i/\A p i)
theorem g9
  (A:V->V->Prop) (hA:Std.Symm A) (x:V->ℝ)
  (hx:∀ i,0<=x i) (p i:V) (hno:¬ jE A p i):
  ao A x p+ao A x i<=av x:=by
 unfold ao av
 rw [←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro j _
 by_cases hp:A p j
 ·have hni:¬ A i j:=by
   intro hij
   exact hno ⟨j,hp,hA.symm i j hij⟩
  simp [hp,hni]
 ·by_cases hi:A i j
  ·simp [hp,hi]
  ·simp [hp,hi,hx j]
theorem ie
  (A:V->V->Prop) (x:V->ℝ) (hx:∀ i,0<=x i) (p:V):
  ag x (dv A x p)=ao A x p:=by
 classical
 unfold ag dv ao
 rw [Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro i _
 by_cases hA:A p i
 ·by_cases hpos:0< x i
  ·simp [hA,hpos]
  ·have hzero:x i=0:=le_antisymm (le_of_not_gt hpos) (hx i)
   simp [hA,hzero]
 ·simp [hA]
theorem eG
  (A:V->V->Prop) (hA:Std.Symm A) (x:V->ℝ)
  (hx:∀ i,0<=x i) (s:ℝ)
  (hlower:∀ i,0< x i->av x-s<=ao A x i)
  (p:V) (hp:s< ao A x p):
  aq A (dv A x p):=by
 classical
 intro i hi j hj
 have hi':0< x i/\A p i:=by
  simpa only [dv,Finset.mem_filter,Finset.mem_univ,true_and] using hi
 have hj':0< x j/\A p j:=by
  simpa only [dv,Finset.mem_filter,Finset.mem_univ,true_and] using hj
 have htri:jE A p i:=by
  by_contra hno
  have hdisjoint:=g9 A hA x hx p i hno
  have hlow:=hlower i hi'.1
  linarith
 obtain ⟨c,hpc,hci⟩:=htri
 refine ⟨?_,?_⟩
 ·exact ⟨p,hA.symm p i hi'.2,hj'.2⟩
 ·exact ⟨c,p,hA.symm c i hci,hA.symm p c hpc,hj'.2⟩
theorem iB
  (A:V->V->Prop) (hA:Std.Symm A) (x:V->ℝ)
  (hx:∀ i,0<=x i) (s:ℝ)
  (hlower:∀ i,0< x i->av x-s<=ao A x i)
  (hcap:∀ K:Finset V,aq A K->ag x K<=s):
  ∀ p,ao A x p<=s:=by
 intro p
 by_contra hnot
 have hp:s< ao A x p:=lt_of_not_ge hnot
 have hK:=eG A hA x hx s hlower p hp
 have hmass:=ie A x hx p
 have hbound:=hcap (dv A x p) hK
 linarith
end Erdos809
namespace Erdos809
variable {V:Type*}
def gT (A:V->V->Prop) (hA:Std.Symm A) (e:Sym2 V):Prop:=
 e∈Sym2.fromRel hA
def nz (A:V->V->Prop) (i:V):Prop:=
 gP A i i
def cg (A:V->V->Prop) (hA:Std.Symm A) (e:Sym2 V):Prop:=
 gT A hA e/\∃ i∈e,nz A i
def jF (A:V->V->Prop) (e f:Sym2 V):Prop:=
 ∃ a b c d,e=s(a,b)/\f=s(c,d)/\
  jE A a c/\gP A b d
theorem m1 (A:V->V->Prop) (hA:Std.Symm A)
  {a b:V} (h:jE A a b):jE A b a:=by
 obtain ⟨k,hak,hkb⟩:=h
 exact ⟨k,hA.symm k b hkb,hA.symm a k hak⟩
theorem mt (A:V->V->Prop) (hA:Std.Symm A)
  {a b:V} (h:gP A a b):gP A b a:=by
 obtain ⟨k,l,hak,hkl,hlb⟩:=h
 exact ⟨l,k,hA.symm l b hlb,hA.symm k l hkl,hA.symm a k hak⟩
theorem ms (A:V->V->Prop) (hA:Std.Symm A):
  Std.Symm (jF A):=by
 constructor
 intro e f h
 obtain ⟨a,b,c,d,he,hf,htwo,hthree⟩:=h
 exact ⟨c,d,a,b,hf,he,m1 A hA htwo,
  mt A hA hthree⟩
def J23 (A:V->V->Prop) (hA:Std.Symm A):SimpleGraph (Sym2 V) where
 Adj e f:=e≠f/\cg A hA e/\cg A hA f/\jF A e f
 symm.symm e f h:=by
  exact ⟨h.1.symm,h.2.2.1,h.2.1,
   (ms A hA).symm e f h.2.2.2⟩
 loopless.irrefl e h:=by
  exact h.1 rfl
theorem lq (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K)
  {a b c d:V} (ha:a∈K) (hb:b∈K)
  (hc:c∈K) (hd:d∈K) (hab:A a b) (hcd:A c d)
  (hne:s(a,b)≠s(c,d)):
  (J23 A hA).Adj s(a,b) s(c,d):=by
 refine ⟨hne,?_,?_,⟨a,b,c,d,rfl,rfl,
  (hK a ha c hc).1,(hK b hb d hd).2⟩⟩
 ·exact ⟨hab,a,Sym2.mem_mk_left a b,(hK a ha a ha).2⟩
 ·exact ⟨hcd,c,Sym2.mem_mk_left c d,(hK c hc c hc).2⟩
theorem l5 (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K)
  {a b i x:V} (ha:a∈K) (hb:b∈K) (hi:i∈K)
  (hab:A a b) (hix:A i x)
  (hne:s(a,b)≠s(i,x)):
  (J23 A hA).Adj s(a,b) s(i,x):=by
 have hthree:gP A b x:=by
  obtain ⟨k,hbk,hki⟩:=(hK b hb i hi).1
  exact ⟨k,i,hbk,hki,hix⟩
 refine ⟨hne,?_,?_,⟨a,b,i,x,rfl,rfl,(hK a ha i hi).1,hthree⟩⟩
 ·exact ⟨hab,a,Sym2.mem_mk_left a b,(hK a ha a ha).2⟩
 ·exact ⟨hix,i,Sym2.mem_mk_left i x,(hK i hi i hi).2⟩
def cm (A:V->V->Prop) (K:Finset V) (e:Sym2 V):Prop:=
 ∃ a∈K,∃ b∈K,A a b/\e=s(a,b)
theorem fZ (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K):
  (J23 A hA).IsClique {e | cm A K e}:=by
 intro e he f hf hne
 obtain ⟨a,ha,b,hb,hab,rfl⟩:=he
 obtain ⟨c,hc,d,hd,hcd,rfl⟩:=hf
 exact lq A hA K hK ha hb hc hd hab hcd hne
def bD (A:V->V->Prop) (hA:Std.Symm A):SimpleGraph V where
 Adj x y:=x≠y/\(jE A x y\/gP A x y)
 symm.symm x y h:=by
  refine ⟨h.1.symm,?_⟩
  rcases h.2 with htwo | hthree
  ·exact Or.inl (m1 A hA htwo)
  ·exact Or.inr (mt A hA hthree)
 loopless.irrefl x h:=by
  exact h.1 rfl
abbrev aH (A:V->V->Prop) (K:Finset V):=
 {p:V × V//p.1∈K/\p.2∉K/\A p.1 p.2}
def aH.mf {A:V->V->Prop} {K:Finset V} (e:aH A K):Sym2 V:=
 s(e.1.1,e.1.2)
def aH.cA {A:V->V->Prop} {K:Finset V} (e:aH A K):V:=
 e.1.2
theorem f0 (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K)
  {e:Sym2 V} (he:cm A K e) (f:aH A K):
  (J23 A hA).Adj e f.mf:=by
 obtain ⟨a,ha,b,hb,hab,rfl⟩:=he
 have hne:s(a,b)≠f.mf:=by
  intro heq
  have hout:f.cA∈s(a,b):=by
   rw [heq]
   exact Sym2.mem_mk_right f.1.1 f.1.2
  rcases Sym2.mem_iff.mp hout with hx | hx
  ·change f.1.2=a at hx
   exact f.2.2.1 (hx.symm ▸ ha)
  ·change f.1.2=b at hx
   exact f.2.2.1 (hx.symm ▸ hb)
 exact l5 A hA K hK ha hb f.2.1 hab f.2.2.2 hne
theorem aH.kr (A:V->V->Prop) (K:Finset V):
  Function.Injective (aH.mf (A:=A) (K:=K)):=by
 intro e f hef
 change s(e.1.1,e.1.2)=s(f.1.1,f.1.2) at hef
 rcases Sym2.mk_eq_mk_iff.mp hef with h | h
 ·exact Subtype.ext h
 ·exfalso
  have hfirst:e.1.1=f.1.2:=congrArg Prod.fst h
  exact f.2.2.1 (hfirst ▸ e.2.1)
def bE (A:V->V->Prop) (hA:Std.Symm A) (K:Finset V):
  SimpleGraph (aH A K):=
 (J23 A hA).comap aH.mf
theorem gR (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K) (e:aH A K):
  cg A hA e.mf:=by
 change cg A hA s(e.1.1,e.1.2)
 exact ⟨e.2.2.2,e.1.1,Sym2.mem_mk_left _ _,(hK e.1.1 e.2.1 e.1.1 e.2.1).2⟩
theorem eW (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K)
  (e f:aH A K) (hne:e≠f)
  (htwo:jE A e.cA f.cA):
  (bE A hA K).Adj e f:=by
 have hneEdge:e.mf≠f.mf:=fun h=> hne (aH.kr A K h)
 refine ⟨hneEdge,gR A hA K hK e,
  gR A hA K hK f,?_⟩
 exact ⟨e.1.2,e.1.1,f.1.2,f.1.1,Sym2.eq_swap,
  Sym2.eq_swap,htwo,(hK e.1.1 e.2.1 f.1.1 f.2.1).2⟩
theorem iI (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K)
  (e f:aH A K) (hne:e≠f)
  (hthree:gP A e.cA f.cA):
  (bE A hA K).Adj e f:=by
 have hneEdge:e.mf≠f.mf:=fun h=> hne (aH.kr A K h)
 refine ⟨hneEdge,gR A hA K hK e,
  gR A hA K hK f,?_⟩
 exact ⟨e.1.1,e.1.2,f.1.1,f.1.2,rfl,rfl,
  (hK e.1.1 e.2.1 f.1.1 f.2.1).1,hthree⟩
theorem gL (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K)
  (e f:aH A K) (hne:e≠f)
  (hsame:e.cA=f.cA):
  (bE A hA K).Adj e f:=by
 have htwo:jE A e.cA f.cA:=by
  rw [←hsame]
  exact ⟨e.1.1,hA.symm e.1.1 e.1.2 e.2.2.2,e.2.2.2⟩
 exact eW A hA K hK e f hne htwo
theorem jd (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K) (S:Finset (aH A K))
  (hS:(bE A hA K).IsIndepSet (S:Set (aH A K))):
  Set.InjOn aH.cA (S:Set (aH A K)):=by
 intro e he f hf hsame
 by_contra hne
 exact (hS he hf hne) (gL A hA K hK e f hne hsame)
theorem iJ (A:V->V->Prop) (hA:Std.Symm A)
  [DecidableEq V]
  (K:Finset V) (hK:aq A K) (S:Finset (aH A K))
  (hS:(bE A hA K).IsIndepSet (S:Set (aH A K))):
  (bD A hA).IsIndepSet
   (S.image aH.cA:Set V):=by
 intro x hx y hy hxy hadj
 obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
 obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hy
 have hne:e≠f:=by
  intro h
  subst f
  exact hxy rfl
 rcases hadj.2 with htwo | hthree
 ·exact (hS he hf hne) (eW A hA K hK e f hne htwo)
 ·exact (hS he hf hne) (iI A hA K hK e f hne hthree)
noncomputable def bG (A:V->V->Prop) (K:Finset V) (x:V):
  Finset V:=by
 classical
 exact K.filter (fun i=> A i x)
@[simp]
theorem dA (A:V->V->Prop) (K:Finset V) (x i:V):
  i∈bG A K x↔i∈K/\A i x:=by
 classical
 simp [bG]
theorem fR
  (A:V->V->Prop) (hA:Std.Symm A) (K I:Finset V)
  (hI:(bD A hA).IsIndepSet (I:Set V))
  {x y:V} (hx:x∈I) (hy:y∈I) (hxy:x≠y):
  Disjoint (bG A K x) (bG A K y):=by
 apply Finset.disjoint_left.mpr
 intro i hix hiy
 have htwo:jE A x y:=
  ⟨i,hA.symm i x (dA A K x i |>.mp hix).2,
   (dA A K y i |>.mp hiy).2⟩
 exact (hI hx hy hxy) ⟨hxy,Or.inl htwo⟩
theorem ig
  (A:V->V->Prop) (hA:Std.Symm A) [DecidableEq V]
  (w:V->ℝ) (hw:∀ i,0<=w i) (K I:Finset V)
  (hI:(bD A hA).IsIndepSet (I:Set V)):
  (∑ x∈I,ag w (bG A K x))<=ag w K:=by
 have hpair:(I:Set V).PairwiseDisjoint (bG A K):=by
  intro x hx y hy hxy
  exact fR A hA K I hI hx hy hxy
 have hsubset:I.biUnion (bG A K)⊆K:=by
  intro i hi
  obtain ⟨x,_,hix⟩:=Finset.mem_biUnion.mp hi
  exact (dA A K x i).mp hix |>.1
 calc
  (∑ x∈I,ag w (bG A K x))=
    ∑ i∈I.biUnion (bG A K),w i:=by
     unfold ag
     exact (Finset.sum_biUnion hpair).symm
  _<=ag w K:=by
   unfold ag
   exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun i _ _=> hw i)
end Erdos809
namespace Erdos809
variable {V:Type*} [Fintype V] [DecidableEq V]
def aM (H:SimpleGraph V) (I:Finset V):Prop:=
 I.Nonempty/\H.IsIndepSet (I:Set V)
def aP (z:Finset V->ℝ) (i:V):ℝ:=
 ∑ I:Finset V,if i∈I then z I else 0
def aA (z:Finset V->ℝ):ℝ:=
 ∑ I:Finset V,z I
lemma mg
  (v α β:V->ℝ) (z:Finset V->ℝ)
  (hcover:∀ i,aP z i=v i*α i):
  ∑ i,v i*α i*β i=
   ∑ I:Finset V,z I*∑ i∈I,β i:=by
 calc
  ∑ i,v i*α i*β i=∑ i,β i*aP z i:=by
   apply Finset.sum_congr rfl
   intro i _
   rw [hcover i]
   ring
  _=∑ i,∑ I:Finset V,if i∈I then β i*z I else 0:=by
   apply Finset.sum_congr rfl
   intro i _
   simp only [aP,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro I _
   split_ifs<;> ring
  _=∑ I:Finset V,z I*∑ i∈I,β i:=by
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro I _
   simp only [Finset.mul_sum]
   rw [←Finset.sum_filter]
   simp only [Finset.filter_univ_mem]
   apply Finset.sum_congr rfl
   intro i _
   ring
lemma jj
  (H:SimpleGraph V) (v α y:V->ℝ) (z:Finset V->ℝ)
  (hfeasible:∀ I,aM H I->∑ i∈I,y i<=1)
  (hz:∀ I,0<=z I)
  (hsupport:∀ I,¬ aM H I->z I=0)
  (hcover:∀ i,aP z i=v i*α i):
  ∑ i,v i*α i*y i<=aA z:=by
 rw [mg v α y z hcover]
 unfold aA
 apply Finset.sum_le_sum
 intro I _
 by_cases hI:aM H I
 ·have h:=hfeasible I hI
  have hzi:=hz I
  nlinarith
 ·rw [hsupport I hI]
  simp
theorem j9
  (H:SimpleGraph V) (v α:V->ℝ) (z:Finset V->ℝ)
  (hv:∀ i,0<=v i) (hvsum:∑ i,v i=1)
  (_hα:∀ i,0<=α i)
  (hfeasible:∀ I,aM H I->∑ i∈I,α i<=1)
  (hz:∀ I,0<=z I)
  (hsupport:∀ I,¬ aM H I->z I=0)
  (hcover:∀ i,aP z i=v i*α i):
  (∑ i,v i*α i)-aA z<=(1/4:ℝ):=by
 have hquad:∑ i,v i*α i^2<=aA z:=by
  have heq:∑ i,v i*α i^2=∑ i,v i*α i*α i:=by
   apply Finset.sum_congr rfl
   intro i _
   ring
  rw [heq]
  exact jj H v α α z hfeasible hz hsupport hcover
 have hpoint:∀ i,v i*(α i*(1-α i))<=v i/4:=by
  intro i
  have hs:0<=(α i-1/2)^2:=sq_nonneg _
  have hbound:α i*(1-α i)<=(1/4:ℝ):=by nlinarith
  exact (mul_le_mul_of_nonneg_left hbound (hv i)).trans_eq (by ring)
 have hvar:∑ i,v i*(α i*(1-α i))<=(1/4:ℝ):=by
  calc
   _<=∑ i,v i/4:=Finset.sum_le_sum (by intro i _;exact hpoint i)
   _=(1/4:ℝ):=by
    simp_rw [div_eq_mul_inv]
    rw [←Finset.sum_mul,hvsum]
 have hid:(∑ i,v i*α i)-(∑ i,v i*α i^2)=
   ∑ i,v i*(α i*(1-α i)):=by
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 nlinarith
theorem kB
  (H:SimpleGraph V) (v α:V->ℝ) (z:Finset V->ℝ) (L:Finset V)
  (hv:∀ i,0<=v i) (hvsum:∑ i,v i=1)
  (_hα:∀ i,0<=α i)
  (hfeasible:∀ I,aM H I->∑ i∈I,α i<=1)
  (hz:∀ I,0<=z I)
  (hsupport:∀ I,¬ aM H I->z I=0)
  (hcover:∀ i,aP z i=v i*α i)
  (hclique:H.IsClique (L:Set V))
  (hp:(1/2:ℝ)<=∑ i∈L,v i):
  (∑ i,v i*α i)-aA z<=
   (∑ i∈L,v i)*(1-∑ i∈L,v i):=by
 let p:ℝ:=∑ i∈L,v i
 let δ:ℝ:=2*p-1
 let y:V->ℝ:=fun i=> if i∈L then min 1 (α i+δ) else α i-δ
 have hδ:0<=δ:=by dsimp [δ,p];linarith
 have hdual (I:Finset V) (hI:aM H I):∑ i∈I,y i<=1:=by
  by_cases hex:∃ l∈I,l∈L
  ·obtain ⟨l,hlI,hlL⟩:=hex
   let J:Finset V:=I.erase l
   have hout (i:V) (hi:i∈J):i∉L:=by
    intro hiL
    have hiI:i∈I:=(Finset.mem_erase.mp hi).2
    have hne:i≠l:=(Finset.mem_erase.mp hi).1
    exact (hI.2 hiI hlI hne) (hclique hiL hlL hne)
   have hsumY:(∑ i∈I,y i)=y l+∑ i∈J,(α i-δ):=by
    calc
     _=(∑ i∈J,y i)+y l:=(Finset.sum_erase_add I y hlI).symm
     _=y l+∑ i∈J,(α i-δ):=by
      rw [add_comm]
      apply congrArg (fun x:ℝ=> y l+x)
      apply Finset.sum_congr rfl
      intro i hi
      simp [y,hout i hi]
   have hsumA:(∑ i∈I,α i)=α l+∑ i∈J,α i:=by
    rw [←Finset.sum_erase_add I α hlI,add_comm]
   by_cases hJ:J.Nonempty
   ·obtain ⟨x,hx⟩:=hJ
    have hJbound:(∑ i∈J,(α i-δ))<=(∑ i∈J,α i)-δ:=by
     have hrest:(∑ i∈J.erase x,(α i-δ))<=
       ∑ i∈J.erase x,α i:=by
      apply Finset.sum_le_sum
      intro i _
      linarith
     rw [←Finset.sum_erase_add J (fun i=> α i-δ) hx,
      ←Finset.sum_erase_add J α hx]
     linarith
    calc
     ∑ i∈I,y i=y l+∑ i∈J,(α i-δ):=hsumY
     _<=α l+∑ i∈J,α i:=by
      have hyl:y l<=α l+δ:=by simp [y,hlL]
      linarith
     _=∑ i∈I,α i:=hsumA.symm
     _<=1:=hfeasible I hI
   ·have hJempty:J=∅:=Finset.not_nonempty_iff_eq_empty.mp hJ
    rw [hsumY,hJempty]
    simp [y,hlL]
  ·have hout (i:V) (hi:i∈I):i∉L:=by
    intro hiL
    exact hex ⟨i,hi,hiL⟩
   calc
    ∑ i∈I,y i=∑ i∈I,(α i-δ):=by
     apply Finset.sum_congr rfl
     intro i hi
     simp [y,hout i hi]
    _<=∑ i∈I,α i:=by
     apply Finset.sum_le_sum
     intro i _
     linarith
    _<=1:=hfeasible I hI
 have hweak:∑ i,v i*α i*y i<=aA z:=
  jj H v α y z hdual hz hsupport hcover
 have hpoint (i:V):α i*(1-y i)<=
   if i∈L then (1-p)^2 else p^2:=by
  by_cases hi:i∈L
  ·simp only [hi,↓reduceIte,y]
   by_cases h:α i+δ<=1
   ·rw [min_eq_right h]
    dsimp [δ]
    nlinarith [sq_nonneg (α i-(1-p))]
   ·have h':1<=α i+δ:=le_of_not_ge h
    rw [min_eq_left h']
    nlinarith
  ·simp only [hi,↓reduceIte,y]
   dsimp [δ]
   nlinarith [sq_nonneg (α i-p)]
 have hweighted:∑ i,v i*α i*(1-y i)<=
   ∑ i,v i*(if i∈L then (1-p)^2 else p^2):=by
  apply Finset.sum_le_sum
  intro i _
  have hi:=mul_le_mul_of_nonneg_left (hpoint i) (hv i)
  convert hi using 1
  ring
 have hmass:∑ i,v i*(if i∈L then (1-p)^2 else p^2)=
   p*(1-p):=by
  have hcompl:(∑ i∈Lᶜ,v i)=1-p:=by
   have h:=Finset.sum_add_sum_compl L v
   dsimp [p]
   linarith
  have hfilter:Finset.univ.filter (fun i:V=> i∉L)=Lᶜ:=by
   ext i
   simp
  calc
   ∑ i,v i*(if i∈L then (1-p)^2 else p^2)=
     ∑ i,if i∈L then v i*(1-p)^2 else v i*p^2:=by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs<;> rfl
   _=(∑ i∈L,v i*(1-p)^2)+
      (∑ i∈Lᶜ,v i*p^2):=by
       rw [Finset.sum_ite]
       rw [Finset.filter_univ_mem,hfilter]
   _=p*(1-p):=by
      rw [←Finset.sum_mul,←Finset.sum_mul,hcompl]
      dsimp [p]
      ring
 have hid:(∑ i,v i*α i)-(∑ i,v i*α i*y i)=
   ∑ i,v i*α i*(1-y i):=by
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 dsimp [p] at hmass ⊢
 nlinarith
end Erdos809
namespace Erdos809
variable {E U:Type*} [Fintype E] [DecidableEq E] [Fintype U] [DecidableEq U]
def bN (f:E->U) (d:E->ℝ) (x:U):ℝ:=
 ∑ e:E,if f e=x then d e else 0
def bj (f:E->U) (z:Finset E->ℝ) (J:Finset U):ℝ:=
 ∑ I:Finset E,if I.image f=J then z I else 0
omit [DecidableEq E] [Fintype U] in
theorem kZ (f:E->U) (z:Finset E->ℝ)
  (hz:∀ I,0<=z I) (J:Finset U):
  0<=bj f z J:=by
 unfold bj
 apply Finset.sum_nonneg
 intro I _
 split_ifs
 ·exact hz I
 ·exact le_refl 0
omit [DecidableEq E] in
theorem lH (f:E->U) (z:Finset E->ℝ):
  aA (bj f z)=aA z:=by
 unfold aA bj
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro I _
 simp
omit [Fintype E] [DecidableEq E] [Fintype U] in
theorem ml (f:E->U) (I:Finset E) (x:U) (a:ℝ)
  (hinj:Set.InjOn f (I:Set E)):
  (∑ e∈I,if f e=x then a else 0)=
   if x∈I.image f then a else 0:=by
 rw [←Finset.sum_image (f:=fun y:U=> if y=x then a else 0)
  (g:=f) hinj]
 exact Finset.sum_ite_eq' _ _ _
omit [DecidableEq E] in
theorem ic (f:E->U)
  (z:Finset E->ℝ) (x:U):
  aP (bj f z) x=
   ∑ I:Finset E,if x∈I.image f then z I else 0:=by
 unfold aP bj
 calc
  (∑ J:Finset U,if x∈J then
    ∑ I:Finset E,if I.image f=J then z I else 0 else 0)=
    ∑ J:Finset U,∑ I:Finset E,
     if x∈J/\I.image f=J then z I else 0:=by
   apply Finset.sum_congr rfl
   intro J _
   by_cases hx:x∈J<;> simp [hx]
  _=∑ I:Finset E,∑ J:Finset U,
     if x∈J/\I.image f=J then z I else 0:=Finset.sum_comm
  _=∑ I:Finset E,if x∈I.image f then z I else 0:=by
   apply Finset.sum_congr rfl
   intro I _
   calc
    (∑ J:Finset U,if x∈J/\I.image f=J then z I else 0)=
      ∑ J:Finset U,
       if J=I.image f then (if x∈J then z I else 0) else 0:=by
     apply Finset.sum_congr rfl
     intro J _
     by_cases hJ:J=I.image f<;> by_cases hx:x∈J<;>
      simp [hJ,hx,eq_comm]
    _=if x∈I.image f then z I else 0:=by simp
omit [Fintype U] in
theorem ld (f:E->U)
  (z:Finset E->ℝ) (x:U):
  bN f (aP z) x=
   ∑ I:Finset E,∑ e∈I,if f e=x then z I else 0:=by
 unfold bN aP
 calc
  (∑ e:E,if f e=x then
    ∑ I:Finset E,if e∈I then z I else 0 else 0)=
    ∑ e:E,∑ I:Finset E,
     if f e=x/\e∈I then z I else 0:=by
   apply Finset.sum_congr rfl
   intro e _
   by_cases he:f e=x<;> simp [he]
  _=∑ I:Finset E,∑ e:E,
     if f e=x/\e∈I then z I else 0:=Finset.sum_comm
  _=∑ I:Finset E,∑ e∈I,if f e=x then z I else 0:=by
   apply Finset.sum_congr rfl
   intro I _
   calc
    (∑ e:E,if f e=x/\e∈I then z I else 0)=
      ∑ e:E,if e∈I then (if f e=x then z I else 0) else 0:=by
     apply Finset.sum_congr rfl
     intro e _
     by_cases hI:e∈I<;> by_cases hx:f e=x<;>
      simp [hI,hx]
    _=∑ e∈I,if f e=x then z I else 0:=by simp
theorem j8 (f:E->U) (z:Finset E->ℝ)
  (hinj:∀ I,z I≠0->Set.InjOn f (I:Set E)) (x:U):
  aP (bj f z) x=bN f (aP z) x:=by
 rw [ic,ld]
 apply Finset.sum_congr rfl
 intro I _
 by_cases hzero:z I=0
 ·simp [hzero]
 ·exact (ml f I x (z I) (hinj I hzero)).symm
omit [DecidableEq E] [Fintype U] in
theorem kA (G:SimpleGraph E) (H:SimpleGraph U)
  (f:E->U) (z:Finset E->ℝ)
  (hsupport:∀ I,¬ aM G I->z I=0)
  (himage:∀ I,aM G I->aM H (I.image f))
  (J:Finset U) (hJ:¬ aM H J):
  bj f z J=0:=by
 unfold bj
 apply Finset.sum_eq_zero
 intro I _
 by_cases hI:aM G I
 ·have hne:I.image f≠J:=by
   intro heq
   have himageI:=himage I hI
   rw [heq] at himageI
   exact hJ himageI
  simp [hne]
 ·simp [hsupport I hI]
theorem lp (G:SimpleGraph E) (f:E->U)
  (z:Finset E->ℝ) (d:E->ℝ)
  (hsupport:∀ I,¬ aM G I->z I=0)
  (hinj:∀ I,aM G I->Set.InjOn f (I:Set E))
  (hcover:∀ e,aP z e=d e) (x:U):
  aP (bj f z) x=bN f d x:=by
 have hinj':∀ I,z I≠0->Set.InjOn f (I:Set E):=by
  intro I hz
  apply hinj I
  by_contra hI
  exact hz (hsupport I hI)
 rw [j8 f z hinj' x]
 unfold bN
 apply Finset.sum_congr rfl
 intro e _
 rw [hcover e]
end Erdos809
namespace Erdos809
variable {V:Type*} [Fintype V] [DecidableEq V]
noncomputable instance cutTypeFintype (A:V->V->Prop) (K:Finset V):
  Fintype (aH A K):=by
 classical
 infer_instance
noncomputable instance cutTypeDecidableEq (A:V->V->Prop) (K:Finset V):
  DecidableEq (aH A K):=Classical.decEq _
def aT (w:V->ℝ) {A:V->V->Prop} {K:Finset V}
  (e:aH A K):ℝ:=
 w e.1.1*w e.1.2
theorem iZ
  (A:V->V->Prop) (K:Finset V) (w:V->ℝ)
  (x:V) (hx:x∉K):
  bN aH.cA (aT w (A:=A) (K:=K)) x=
   w x*ag w (bG A K x):=by
 classical
 have hsum:
   (∑ e:aH A K,if e.cA=x then aT w e else 0)=
    ∑ i∈bG A K x,w i*w x:=by
  rw [←Finset.sum_filter]
  apply Finset.sum_bij (fun e _=> e.1.1)
  ·intro e he
   have hxe:e.cA=x:=(Finset.mem_filter.mp he).2
   have hie:e.1.1∈K:=e.2.1
   have hAie:A e.1.1 x:=by
    change e.1.2=x at hxe
    rw [←hxe]
    exact e.2.2.2
   exact (dA A K x e.1.1).mpr ⟨hie,hAie⟩
  ·intro e he f hf hinside
   apply Subtype.ext
   apply Prod.ext hinside
   have heq:e.1.2=x:=(Finset.mem_filter.mp he).2
   have hfq:f.1.2=x:=(Finset.mem_filter.mp hf).2
   exact heq.trans hfq.symm
  ·intro i hi
   have hi':=(dA A K x i).mp hi
   refine ⟨⟨(i,x),hi'.1,hx,hi'.2⟩,?_,rfl⟩
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  ·intro e he
   have heq:e.1.2=x:=(Finset.mem_filter.mp he).2
   simp only [aT]
   rw [heq]
 unfold bN
 rw [hsum]
 unfold ag
 rw [←Finset.sum_mul]
 ring
theorem gN
  (A:V->V->Prop) (K:Finset V) (w:V->ℝ)
  (x:V) (hx:x∈K):
  bN aH.cA (aT w (A:=A) (K:=K)) x=0:=by
 classical
 unfold bN
 apply Finset.sum_eq_zero
 intro e _
 have hne:e.cA≠x:=by
  intro heq
  change e.1.2=x at heq
  exact e.2.2.1 (heq.symm ▸ hx)
 simp [hne]
omit [Fintype V] in
theorem jV
  (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K)
  (S:Finset (aH A K))
  (hS:aM (bE A hA K) S):
  aM (bD A hA) (S.image aH.cA):=by
 refine ⟨?_,iJ A hA K hK S hS.2⟩
 obtain ⟨e,he⟩:=hS.1
 exact ⟨e.cA,Finset.mem_image.mpr ⟨e,he,rfl⟩⟩
theorem ls
  (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K)
  (z:Finset (aH A K)->ℝ) (d:aH A K->ℝ)
  (hz:∀ S,0<=z S)
  (hsupport:∀ S,¬ aM (bE A hA K) S->z S=0)
  (hcover:∀ e,aP z e=d e):
  (∀ T,0<=bj aH.cA z T)/\
  (∀ T,¬ aM (bD A hA) T->
   bj aH.cA z T=0)/\
  (∀ x,aP (bj aH.cA z) x=
   bN aH.cA d x)/\
  aA (bj aH.cA z)=aA z:=by
 classical
 constructor
 ·exact kZ aH.cA z hz
 constructor
 ·exact kA (bE A hA K)
   (bD A hA) aH.cA z hsupport
   (fun S hS=> jV A hA K hK S hS)
 constructor
 ·intro x
  exact lp (bE A hA K)
   aH.cA z d hsupport
   (fun S hS=> jd A hA K hK S hS.2)
   hcover x
 ·exact lH aH.cA z
end Erdos809
namespace Erdos809
variable {E C:Type*} [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]
def aW (f:C->E) (I:Finset E):Finset C:=
 Finset.univ.filter (fun c=> f c∈I)
omit [Fintype E] [DecidableEq C] in
@[simp]
theorem gt (f:C->E) (I:Finset E) (c:C):
  c∈aW f I↔f c∈I:=by
 simp [aW]
def bb (f:C->E) (z:Finset E->ℝ) (J:Finset C):ℝ:=
 if J.Nonempty then
  ∑ I:Finset E,if aW f I=J then z I else 0
 else 0
theorem ky (f:C->E) (z:Finset E->ℝ)
  (hz:∀ I,0<=z I) (J:Finset C):
  0<=bb f z J:=by
 unfold bb
 split_ifs
 ·apply Finset.sum_nonneg
  intro I _
  split_ifs
  ·exact hz I
  ·exact le_refl 0
 ·exact le_refl 0
theorem lo (f:C->E) (z:Finset E->ℝ):
  aA (bb f z)=
   ∑ I:Finset E,if (aW f I).Nonempty then z I else 0:=by
 unfold aA bb
 calc
  (∑ J:Finset C,if J.Nonempty then
    ∑ I:Finset E,if aW f I=J then z I else 0 else 0)=
    ∑ J:Finset C,∑ I:Finset E,
     if J.Nonempty/\aW f I=J then z I else 0:=by
   apply Finset.sum_congr rfl
   intro J _
   by_cases hJ:J.Nonempty<;> simp [hJ]
  _=∑ I:Finset E,∑ J:Finset C,
     if J.Nonempty/\aW f I=J then z I else 0:=
    Finset.sum_comm
  _=∑ I:Finset E,if (aW f I).Nonempty then z I else 0:=by
   apply Finset.sum_congr rfl
   intro I _
   calc
    (∑ J:Finset C,
     if J.Nonempty/\aW f I=J then z I else 0)=
      ∑ J:Finset C,
       if J=aW f I then
        (if J.Nonempty then z I else 0) else 0:=by
     apply Finset.sum_congr rfl
     intro J _
     by_cases hJ:J=aW f I<;>
      by_cases hne:J.Nonempty<;> simp [hJ,hne,eq_comm]
    _=if (aW f I).Nonempty then z I else 0:=by simp
theorem jQ (f:C->E) (z:Finset E->ℝ) (c:C):
  aP (bb f z) c=aP z (f c):=by
 unfold aP bb
 calc
  (∑ J:Finset C,if c∈J then
    (if J.Nonempty then
     ∑ I:Finset E,if aW f I=J then z I else 0 else 0)
    else 0)=
    ∑ J:Finset C,∑ I:Finset E,
     if c∈J/\aW f I=J then z I else 0:=by
   apply Finset.sum_congr rfl
   intro J _
   by_cases hc:c∈J
   ·have hJ:J.Nonempty:=⟨c,hc⟩
    simp [hc,hJ]
   ·simp [hc]
  _=∑ I:Finset E,∑ J:Finset C,
     if c∈J/\aW f I=J then z I else 0:=Finset.sum_comm
  _=∑ I:Finset E,if f c∈I then z I else 0:=by
   apply Finset.sum_congr rfl
   intro I _
   calc
    (∑ J:Finset C,if c∈J/\aW f I=J then z I else 0)=
      if c∈aW f I then z I else 0:=by
     calc
      _=∑ J:Finset C,
         if J=aW f I then (if c∈J then z I else 0)
          else 0:=by
        apply Finset.sum_congr rfl
        intro J _
        by_cases hJ:J=aW f I<;>
         by_cases hc:c∈J<;> simp [hJ,hc,eq_comm]
      _=_:=by simp
    _=_:=by simp
omit [Fintype E] [DecidableEq C] in
theorem kx (H:SimpleGraph E) (f:C->E)
  (I:Finset E) (hI:aM H I)
  (hne:(aW f I).Nonempty):
  aM (H.comap f) (aW f I):=by
 refine ⟨hne,?_⟩
 intro c hc d hd hcd hadj
 change H.Adj (f c) (f d) at hadj
 have hfc:f c∈I:=(gt f I c).mp hc
 have hfd:f d∈I:=(gt f I d).mp hd
 have hnefd:f c≠f d:=hadj.ne
 exact (hI.2 hfc hfd hnefd) hadj
theorem j7 (H:SimpleGraph E) (f:C->E)
  (z:Finset E->ℝ)
  (hsupport:∀ I,¬ aM H I->z I=0)
  (J:Finset C) (hJ:¬ aM (H.comap f) J):
  bb f z J=0:=by
 unfold bb
 by_cases hne:J.Nonempty
 ·simp only [hne,↓reduceIte]
  apply Finset.sum_eq_zero
  intro I _
  by_cases hI:aM H I
  ·have hneq:aW f I≠J:=by
    intro heq
    exact hJ (heq ▸ kx H f I hI (heq ▸ hne))
   simp [hneq]
  ·simp [hsupport I hI]
 ·simp [hne]
theorem gv
  (H:SimpleGraph E) (f:C->E) (P:Finset E)
  (hclique:H.IsClique (P:Set E))
  (hjoin:∀ e∈P,∀ c:C,H.Adj e (f c))
  (z:Finset E->ℝ) (hz:∀ I,0<=z I)
  (hsupport:∀ I,¬ aM H I->z I=0):
  (∑ e∈P,aP z e)+aA (bb f z)<=
   aA z:=by
 have hcoverage:(∑ e∈P,aP z e)=
   ∑ I:Finset E,∑ e∈P,if e∈I then z I else 0:=by
  unfold aP
  exact Finset.sum_comm
 rw [hcoverage,lo]
 unfold aA
 rw [←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro I _
 by_cases hzero:z I=0
 ·simp [hzero]
 have hI:aM H I:=by
  by_contra hbad
  exact hzero (hsupport I hbad)
 by_cases hT:(aW f I).Nonempty
 ·have hnone:∀ e∈P,e∉I:=by
   obtain ⟨c,hc⟩:=hT
   have hfc:f c∈I:=(gt f I c).mp hc
   intro e heP heI
   have hadj:=hjoin e heP c
   exact (hI.2 heI hfc hadj.ne) hadj
  have hsumzero:(∑ e∈P,if e∈I then z I else 0)=0:=by
   apply Finset.sum_eq_zero
   intro e heP
   simp [hnone e heP]
  simp [hT,hsumzero]
 ·let X:Finset E:=P.filter (fun e=> e∈I)
  have hcard:X.card<=1:=by
   apply Finset.card_le_one.mpr
   intro e he f hf
   obtain ⟨heP,heI⟩:=Finset.mem_filter.mp he
   obtain ⟨hfP,hfI⟩:=Finset.mem_filter.mp hf
   by_contra hne
   exact (hI.2 heI hfI hne) (hclique heP hfP hne)
  have hsum:(∑ e∈P,if e∈I then z I else 0)=(X.card:ℝ)*z I:=by
   rw [←Finset.sum_filter]
   simp [X]
  have hcardR:(X.card:ℝ)<=1:=by exact_mod_cast hcard
  have hbound:=mul_le_mul_of_nonneg_right hcardR (hz I)
  simp only [hT,↓reduceIte,add_zero]
  rw [hsum]
  nlinarith
end Erdos809
namespace Erdos809
variable {V:Type*} [Fintype V] [DecidableEq V]
noncomputable def bp (A:V->V->Prop) (K:Finset V):
  Finset (Sym2 V):=by
 classical
 exact Finset.univ.filter (cm A K)
omit [DecidableEq V] in
@[simp]
theorem cw (A:V->V->Prop) (K:Finset V) (e:Sym2 V):
  e∈bp A K↔cm A K e:=by
 classical
 simp [bp]
theorem iO
  (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K)
  (w:V->ℝ) (d:Sym2 V->ℝ)
  (z:Finset (Sym2 V)->ℝ)
  (hz:∀ I,0<=z I)
  (hsupport:∀ I,¬ aM (J23 A hA) I->z I=0)
  (hcover:∀ e,aP z e=d e)
  (hcut:∀ c:aH A K,d c.mf=aT w c):
  (∀ J:Finset (aH A K),
   0<=bb (aH.mf (A:=A) (K:=K)) z J)/\
  (∀ J:Finset (aH A K),¬ aM (bE A hA K) J->
   bb (aH.mf (A:=A) (K:=K)) z J=0)/\
  (∀ c:aH A K,
   aP (bb (aH.mf (A:=A) (K:=K)) z) c=
    aT w c)/\
  (∑ e∈bp A K,d e)+
    aA (bb (aH.mf (A:=A) (K:=K)) z)<=
   aA z:=by
 classical
 have hclique:(J23 A hA).IsClique (bp A K:Set (Sym2 V)):=by
  intro e he f hf hne
  exact fZ A hA K hK
   ((cw A K e).mp he) ((cw A K f).mp hf) hne
 have hjoin:∀ e∈bp A K,∀ c:aH A K,
   (J23 A hA).Adj e c.mf:=by
  intro e he c
  exact f0 A hA K hK
   ((cw A K e).mp he) c
 have hcost:=gv (J23 A hA)
  (aH.mf (A:=A) (K:=K)) (bp A K)
  hclique hjoin z hz hsupport
 have hmass:(∑ e∈bp A K,d e)=
   ∑ e∈bp A K,aP z e:=by
  apply Finset.sum_congr rfl
  intro e _
  exact (hcover e).symm
 rw [←hmass] at hcost
 constructor
 ·exact ky (aH.mf (A:=A) (K:=K)) z hz
 constructor
 ·exact j7 (J23 A hA)
   (aH.mf (A:=A) (K:=K)) z hsupport
 constructor
 ·intro c
  rw [jQ,hcover,hcut]
 ·exact hcost
end Erdos809
namespace Erdos809
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem j5
  (A:V->V->Prop) (K:Finset V) (w:V->ℝ):
  (∑ x:V,bN aH.cA
   (aT w (A:=A) (K:=K)) x)=
   ∑ e:aH A K,aT w e:=by
 classical
 unfold bN
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro e _
 simp
theorem ko
  (A:V->V->Prop) (hA:Std.Symm A)
  (w:V->ℝ) (hw:∀ i,0<=w i) (hwt:av w=1)
  (K:Finset V) (hK:aq A K)
  (hm:0< ag w K) (hu:0< 1-ag w K)
  (z:Finset (aH A K)->ℝ)
  (hz:∀ S,0<=z S)
  (hsupport:∀ S,¬ aM (bE A hA K) S->z S=0)
  (hcover:∀ e,aP z e=aT w e):
  ((∑ e:aH A K,aT w e)-aA z<=
   ag w K*(1-ag w K)/4)/\
  (∀ L:Finset V,L⊆Kᶜ->
   (bD A hA).IsClique (L:Set V)->
   (1-ag w K)/2<=ag w L->
   (1-ag w K)*
     ((∑ e:aH A K,aT w e)-aA z)<=
    ag w K*ag w L*
     ((1-ag w K)-ag w L)):=by
 classical
 let m:ℝ:=ag w K
 let u:ℝ:=1-m
 let g:V->ℝ:=fun x=> ag w (bG A K x)
 let v:V->ℝ:=fun x=> if x∈K then 0 else w x/u
 let α:V->ℝ:=fun x=> g x/m
 let zout:Finset V->ℝ:=bj aH.cA z
 let zn:Finset V->ℝ:=fun T=> zout T/(m*u)
 have hmu:0< m*u:=mul_pos hm hu
 have hproj:=ls A hA K hK z
  (aT w (A:=A) (K:=K)) hz hsupport hcover
 have hcompl:(∑ x∈Kᶜ,w x)=u:=by
  have h:=Finset.sum_add_sum_compl K w
  dsimp [u,m,av,ag] at*
  linarith
 have hv (x:V):0<=v x:=by
  by_cases hx:x∈K
  ·simp [v,hx]
  ·simp only [v,hx,↓reduceIte]
   exact div_nonneg (hw x) (le_of_lt hu)
 have hvsum:(∑ x:V,v x)=1:=by
  have hfilter:Finset.univ.filter (fun x:V=> x∉K)=Kᶜ:=by
   ext x
   simp
  calc
   (∑ x:V,v x)=∑ x:V,if x∈K then (0:ℝ) else w x/u:=rfl
   _=(∑ x∈K,(0:ℝ))+(∑ x∈Kᶜ,w x/u):=by
    rw [Finset.sum_ite,Finset.filter_univ_mem,hfilter]
   _=1:=by
    simp only [Finset.sum_const_zero,zero_add,←Finset.sum_div,hcompl]
    exact div_self (ne_of_gt hu)
 have hα (x:V):0<=α x:=by
  apply div_nonneg
  ·dsimp [g,ag]
   exact Finset.sum_nonneg (fun i _=> hw i)
  ·exact le_of_lt hm
 have hfeasible (I:Finset V) (hI:aM (bD A hA) I):
   (∑ x∈I,α x)<=1:=by
  have hg:=ig A hA w hw K I hI.2
  change (∑ x∈I,g x)<=m at hg
  change (∑ x∈I,g x/m)<=1
  rw [←Finset.sum_div]
  exact (div_le_iff₀ hm).mpr (by nlinarith)
 have hzn (T:Finset V):0<=zn T:=
  div_nonneg (hproj.1 T) (le_of_lt hmu)
 have hsupportN (T:Finset V) (hT:¬ aM (bD A hA) T):
   zn T=0:=by
  unfold zn zout
  rw [hproj.2.1 T hT]
  simp
 have hcoverageN (x:V):aP zn x=aP zout x/(m*u):=by
  unfold aP zn
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hx:x∈T<;> simp [hx]
 have hnormalized (x:V):
   bN aH.cA (aT w (A:=A) (K:=K)) x=
    m*u*(v x*α x):=by
  by_cases hx:x∈K
  ·rw [gN A K w x hx]
   simp [v,hx]
  ·rw [iZ A K w x hx]
   simp only [v,hx,↓reduceIte,α,g]
   have hmne:m≠0:=ne_of_gt hm
   have hune:u≠0:=ne_of_gt hu
   have hrec:m*u*m⁻¹*u⁻¹=1:=by
    calc
     _=(m*m⁻¹)*(u*u⁻¹):=by ring
     _=1:=by simp [hmne,hune]
   calc
    w x*ag w (bG A K x)=
      w x*ag w (bG A K x)*
       (m*u*m⁻¹*u⁻¹):=by rw [hrec];ring
    _=_:=by ring
 have hcoverN (x:V):aP zn x=v x*α x:=by
  rw [hcoverageN,hproj.2.2.1 x,hnormalized x]
  exact mul_div_cancel_left₀ _ (ne_of_gt hmu)
 have hquarter:=j9 (bD A hA)
  v α zn hv hvsum hα hfeasible hzn hsupportN hcoverN
 have hcostN:aA zn=aA z/(m*u):=by
  unfold aA zn
  rw [←Finset.sum_div]
  exact congrArg (fun t:ℝ=> t/(m*u)) hproj.2.2.2
 have hdemandN:(∑ x:V,v x*α x)=
   (∑ e:aH A K,aT w e)/(m*u):=by
  have hs:=j5 A K w
  have hsum:=Finset.sum_congr rfl (fun x (_:x∈(Finset.univ:Finset V))=>
   hnormalized x)
  rw [hsum,←Finset.mul_sum] at hs
  apply (eq_div_iff (ne_of_gt hmu)).mpr
  simpa [mul_comm] using hs
 constructor
 ·rw [hdemandN,hcostN] at hquarter
  have hscaled:=mul_le_mul_of_nonneg_left hquarter (le_of_lt hmu)
  dsimp [m,u] at hscaled ⊢
  field_simp at hscaled
  nlinarith
 ·intro L hLK hLc hLm
  have hLnorm:(∑ x∈L,v x)=ag w L/u:=by
   unfold ag
   calc
    (∑ x∈L,v x)=∑ x∈L,w x/u:=by
     apply Finset.sum_congr rfl
     intro x hx
     have hxout:x∉K:=Finset.mem_compl.mp (hLK hx)
     simp [v,hxout]
    _=(∑ x∈L,w x)/u:=by rw [Finset.sum_div]
  have hpN:(1/2:ℝ)<=∑ x∈L,v x:=by
   rw [hLnorm]
   apply (le_div_iff₀ hu).mpr
   change u/2<=ag w L at hLm
   nlinarith
  have hcliqueBound:=kB (bD A hA)
   v α zn L hv hvsum hα hfeasible hzn hsupportN hcoverN hLc hpN
  rw [hdemandN,hcostN,hLnorm] at hcliqueBound
  have hmne:m≠0:=ne_of_gt hm
  have hune:u≠0:=ne_of_gt hu
  have hscaled:=mul_le_mul_of_nonneg_left hcliqueBound
   (show 0<=m*u^2 by positivity)
  dsimp [m,u] at hscaled ⊢
  field_simp [hmne,hune] at hscaled
  nlinarith
theorem lK
  (A:V->V->Prop) (hA:Std.Symm A)
  (w:V->ℝ) (hw:∀ i,0<=w i) (hwt:av w=1)
  (K:Finset V) (hK:aq A K)
  (hm:0< ag w K) (hu:0< 1-ag w K)
  (z:Finset (aH A K)->ℝ)
  (hz:∀ S,0<=z S)
  (hsupport:∀ S,¬ aM (bE A hA K) S->z S=0)
  (hcover:∀ e,aP z e=aT w e):
  (∑ e:aH A K,aT w e)-aA z<=
   ag w K*(1-ag w K)/4:=
 (ko A hA w hw hwt K hK hm hu z hz hsupport hcover).1
theorem l8
  (A:V->V->Prop) (hA:Std.Symm A)
  (w:V->ℝ) (hw:∀ i,0<=w i) (hwt:av w=1)
  (K:Finset V) (hK:aq A K)
  (hm:0< ag w K) (hu:0< 1-ag w K)
  (z:Finset (aH A K)->ℝ)
  (hz:∀ S,0<=z S)
  (hsupport:∀ S,¬ aM (bE A hA K) S->z S=0)
  (hcover:∀ e,aP z e=aT w e)
  (L:Finset V) (hLK:L⊆Kᶜ)
  (hLc:(bD A hA).IsClique (L:Set V))
  (hLm:(1-ag w K)/2<=ag w L):
  (1-ag w K)*
    ((∑ e:aH A K,aT w e)-aA z)<=
   ag w K*ag w L*
    ((1-ag w K)-ag w L):=
 (ko A hA w hw hwt K hK hm hu z hz hsupport hcover).2
  L hLK hLc hLm
end Erdos809
namespace Erdos809
theorem k1
  {m u c s:ℝ}
  (hmu:m+u=1)
  (hc:c<=u^2/4)
  (hs:s<=m*u/4):
  c+s<=u/4:=by
 have hunit:(m+u)*u=u:=by rw [hmu];ring
 nlinarith
theorem k2
  {m u c s l:ℝ}
  (hmu:m+u=1)
  (hu:0< u)
  (hm:u<=m)
  (hc:u^2/4<=c)
  (hl:c-u^2/4<=(l-u/2)^2)
  (hs:u*s<=m*l*(u-l)):
  c+s<=u/4:=by
 have hm0:0<=m:=by linarith
 have hweighted:=mul_le_mul_of_nonneg_left hl hm0
 have hcut:u*s<=m*(u^2/2-c):=by
  nlinarith
 have hmc:0<=(m-u)*(c-u^2/4):=by
  apply mul_nonneg
  ·linarith
  ·linarith
 have hunit:(m+u)*u^2=u^2:=by rw [hmu];ring
 have htarget:u*(c+s)<=u*(u/4):=by
  nlinarith
 exact le_of_mul_le_mul_left htarget hu
theorem lM
  {u c l:ℝ}
  (hc:u^2/4<=c)
  (hl:u/2+Real.sqrt (c-u^2/4)<=l):
  c-u^2/4<=(l-u/2)^2:=by
 have hnonneg:0<=c-u^2/4:=by linarith
 have hsqrt:0<=Real.sqrt (c-u^2/4):=Real.sqrt_nonneg _
 have hle:Real.sqrt (c-u^2/4)<=l-u/2:=by linarith
 have hsquare:(Real.sqrt (c-u^2/4))^2=c-u^2/4:=
  Real.sq_sqrt hnonneg
 have hprod:0<=(l-u/2-Real.sqrt (c-u^2/4))*
   (l-u/2+Real.sqrt (c-u^2/4)):=by
  apply mul_nonneg
  ·linarith
  ·linarith
 nlinarith
theorem i5
  {m u c s l:ℝ}
  (hmu:m+u=1)
  (hu:0< u)
  (hm:u<=m)
  (hc:u^2/4<=c)
  (hl:u/2+Real.sqrt (c-u^2/4)<=l)
  (hs:u*s<=m*l*(u-l)):
  c+s<=u/4:=
 k2 hmu hu hm hc (lM hc hl) hs
end Erdos809
namespace Erdos809
open Finset Filter
open scoped Topology
variable {V:Type*} [DecidableEq V]
def aC (x:V->ℝ) (p:V) (s t:ℝ) (i:V):ℝ:=
 (1+t)*x i-if i=p then t*s else 0
theorem eM (x:V->ℝ) (p:V) (s t:ℝ) (K:Finset V):
  (∑ i∈K,aC x p s t i)=
   (1+t)*(∑ i∈K,x i)-if p∈K then t*s else 0:=by
 classical
 simp only [aC,Finset.sum_sub_distrib,←Finset.mul_sum,
  Finset.sum_ite_eq']
theorem dG (x:V->ℝ) (p:V) (s:ℝ)
  (F:Finset (Finset V))
  (hx:∀ i,0<=x i) (hxp:0< x p)
  (hbound:∀ K∈F,(∑ i∈K,x i)<=s)
  (hstrict:∀ K∈F,p∉K->(∑ i∈K,x i)< s):
  ∀ᶠ t in 𝓝[>] (0:ℝ),0< t/\
   (∀ i,0<=aC x p s t i)/\
   (∀ K∈F,(∑ i∈K,aC x p s t i)<=s):=by
 have hposP:∀ᶠ t in 𝓝 (0:ℝ),0< aC x p s t p:=by
  have hc:ContinuousAt (fun t:ℝ=> aC x p s t p) 0:=by
   have heq:(fun t:ℝ=> aC x p s t p)=
     (fun t:ℝ=> (1+t)*x p-t*s):=by
    funext t
    simp [aC]
   rw [heq]
   fun_prop
  have h:=(continuousAt_const.eventually_lt hc) (by simpa [aC] using hxp)
  exact h
 have hslack:∀ᶠ t in 𝓝 (0:ℝ),
   ∀ K∈F,p∉K->(∑ i∈K,aC x p s t i)< s:=by
  rw [Filter.eventually_all_finset]
  intro K hK
  by_cases hpK:p∈K
  ·exact Filter.Eventually.of_forall (fun _ hnot=> False.elim (hnot hpK))
  ·have hc:ContinuousAt (fun t:ℝ=> ∑ i∈K,aC x p s t i) 0:=by
    have heq:(fun t:ℝ=> ∑ i∈K,aC x p s t i)=
      (fun t:ℝ=> (1+t)*∑ i∈K,x i):=by
     funext t
     simp only [eM,hpK,ite_false]
     ring
    rw [heq]
    fun_prop
   have h0:(∑ i∈K,aC x p s 0 i)=∑ i∈K,x i:=by
    simp [eM]
   have h:=hc.eventually_lt continuousAt_const (by simpa [h0] using hstrict K hK hpK)
   exact h.mono (fun _ ht _=> ht)
 have hnear:∀ᶠ t in 𝓝[>] (0:ℝ),
   0< t/\0< aC x p s t p/\
    (∀ K∈F,p∉K->(∑ i∈K,aC x p s t i)< s):=by
  have h:∀ᶠ t in 𝓝[>] (0:ℝ),
    0< aC x p s t p/\
     (∀ K∈F,p∉K->(∑ i∈K,aC x p s t i)< s):=
   eventually_nhdsWithin_of_eventually_nhds (hposP.and hslack)
  have hgt:∀ᶠ t in 𝓝[>] (0:ℝ),0< t:=self_mem_nhdsWithin
  exact (hgt.and h).mono
   (fun _ h=> ⟨h.1,h.2.1,h.2.2⟩)
 filter_upwards [hnear] with t ⟨ht,hposP',hslack'⟩
 refine ⟨ht,?_,?_⟩
 ·intro i
  by_cases hip:i=p
  ·subst i
   exact le_of_lt hposP'
  ·have ht1:0<=1+t:=by linarith
   simpa [aC,hip] using mul_nonneg ht1 (hx i)
 ·intro K hK
  by_cases hpK:p∈K
  ·simp only [eM,hpK,ite_true]
   have hslackK:0<=s-∑ i∈K,x i:=sub_nonneg.mpr (hbound K hK)
   have hprod:=mul_nonneg (le_of_lt ht) hslackK
   nlinarith
  ·exact le_of_lt (hslack' K hK hpK)
theorem b5
  (x:V->ℝ) (p:V) (s:ℝ) (F:Finset (Finset V))
  (hx:∀ i,0<=x i) (hxp:0< x p)
  (hbound:∀ K∈F,(∑ i∈K,x i)<=s)
  (htight:∀ K∈F,(∑ i∈K,x i)=s->p∈K):
  ∀ᶠ t in 𝓝[>] (0:ℝ),0< t/\
   (∀ i,0<=aC x p s t i)/\
   (∀ K∈F,(∑ i∈K,aC x p s t i)<=s):=by
 apply dG x p s F hx hxp hbound
 intro K hK hpK
 exact lt_of_le_of_ne (hbound K hK) (fun heq=> hpK (htight K hK heq))
section Quadratic
variable [Fintype V]
def bw (x:V->ℝ) (p:V) (s:ℝ) (i:V):ℝ:=
 x i-if i=p then s else 0
omit [Fintype V] in
theorem h7 (x:V->ℝ) (p:V) (s t:ℝ) (i:V):
  aC x p s t i=x i+t*bw x p s i:=by
 by_cases hip:i=p<;> simp [aC,bw,hip]<;> ring
theorem kX (x:V->ℝ) (p:V) (s t:ℝ):
  (∑ i,aC x p s t i)=(1+t)*(∑ i,x i)-t*s:=by
 classical
 simpa using eM x p s t Finset.univ
noncomputable def ay (A:V->V->ℝ) (s:ℝ) (x:V->ℝ):ℝ:=
 aF A x-(s^2+((∑ i,x i)-s)^2)/2
theorem ia (A:V->V->ℝ)
  (hAsym:∀ i j,A i j=A j i)
  (x:V->ℝ) (p:V) (s t:ℝ):
  aF A (aC x p s t)=
   aF A x+t*(2*aF A x-s*degree A x p)+
    t^2*aF A (bw x p s):=by
 classical
 let z:=bw x p s
 have hw (i:V):aC x p s t i=x i+t*z i:=
  h7 x p s t i
 have hcross:
   (∑ i,∑ j,A i j*x i*z j)=
    (∑ i,∑ j,A i j*z i*x j):=by
  calc
   (∑ i,∑ j,A i j*x i*z j)=
     ∑ j,∑ i,A i j*x i*z j:=by rw [sum_comm]
   _=∑ j,∑ i,A j i*z j*x i:=by
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [hAsym i j]
    ring
   _=∑ i,∑ j,A i j*z i*x j:=rfl
 have hdegree:
   (∑ i,∑ j,A i j*z i*x j)=∑ i,z i*degree A x i:=by
  apply sum_congr rfl
  intro i _
  unfold degree
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring
 have henergyDegree:
   (∑ i,x i*degree A x i)=2*aF A x:=by
  calc
   (∑ i,x i*degree A x i)=∑ i,∑ j,A i j*x i*x j:=by
    apply sum_congr rfl
    intro i _
    unfold degree
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
   _=2*aF A x:=by unfold aF;ring
 have hdirectionMoment:
   (∑ i,z i*degree A x i)=
    2*aF A x-s*degree A x p:=by
  unfold z bw
  simp only [sub_mul,sum_sub_distrib]
  have hpoint:(∑ i,(if i=p then s else 0)*degree A x i)=
    s*degree A x p:=by simp
  rw [hpoint]
  rw [henergyDegree]
 have hexpand:
   (∑ i,∑ j,A i j*(x i+t*z i)*(x j+t*z j))=
    (∑ i,∑ j,A i j*x i*x j)+
    t*(∑ i,∑ j,A i j*z i*x j)+
    t*(∑ i,∑ j,A i j*x i*z j)+
    t^2*(∑ i,∑ j,A i j*z i*z j):=by
  calc
   _=∑ i,∑ j,
     (A i j*x i*x j+t*(A i j*z i*x j)+
      t*(A i j*x i*z j)+t^2*(A i j*z i*z j)):=by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
   _=_:=by simp only [sum_add_distrib,mul_sum]
 unfold aF
 simp_rw [hw]
 rw [hexpand,hcross,hdegree,hdirectionMoment]
 simp only [aF]
 dsimp [z]
 ring
theorem ge (A:V->V->ℝ)
  (hAsym:∀ i j,A i j=A j i)
  (x:V->ℝ) (p:V) (s t:ℝ):
  ay A s (aC x p s t)-
    ay A s x=
   t*(2*aF A x-s*degree A x p-((∑ i,x i)-s)^2)+
    t^2*(aF A (bw x p s)-
     ((∑ i,x i)-s)^2/2):=by
 rw [ay,ay,
  ia A hAsym x p s t,kX]
 ring
theorem d0
  (A:V->V->ℝ) (hAsym:∀ i j,A i j=A j i)
  (x:V->ℝ) (p:V) (s:ℝ)
  (hmax:∀ᶠ t in 𝓝[>] (0:ℝ),
   ay A s (aC x p s t)<=
    ay A s x):
  2*aF A x-((∑ i,x i)-s)*(∑ i,x i)<=
   s*(degree A x p-((∑ i,x i)-s)):=by
 let u:=(∑ i,x i)-s
 let a:=2*aF A x-s*degree A x p-u^2
 let b:=aF A (bw x p s)-u^2/2
 have hpoly (t:ℝ):
   ay A s (aC x p s t)-
     ay A s x=t*a+t^2*b:=by
  simpa only [a,b,u] using ge A hAsym x p s t
 have hquad:∀ᶠ t in 𝓝[>] (0:ℝ),t*a+t^2*b<=0:=
  hmax.mono (fun t ht=> by rw [←hpoly t];linarith)
 have hgt:∀ᶠ t in 𝓝[>] (0:ℝ),0< t:=self_mem_nhdsWithin
 have hdiv:∀ᶠ t in 𝓝[>] (0:ℝ),a+t*b<=0:=by
  filter_upwards [hquad,hgt] with t hq ht
  have hfactor:t*(a+t*b)=t*a+t^2*b:=by ring
  rw [←hfactor] at hq
  exact nonpos_of_mul_nonpos_right hq ht
 have hlim:Tendsto (fun t:ℝ=> a+t*b) (𝓝[>] (0:ℝ)) (𝓝 a):=by
  have hc:ContinuousAt (fun t:ℝ=> a+t*b) 0:=by fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
 have ha:a<=0:=le_of_tendsto hlim hdiv
 dsimp [a,u] at ha
 nlinarith
def dc (x:V->ℝ) (p:V) (t:ℝ) (i:V):ℝ:=
 x i-if i=p then t else 0
theorem mz (x:V->ℝ) (p:V) (t:ℝ):
  (∑ i,dc x p t i)=(∑ i,x i)-t:=by
 classical
 simp only [dc,Finset.sum_sub_distrib,Finset.sum_ite_eq',
  Finset.mem_univ,ite_true]
theorem jR (A:V->V->ℝ)
  (hAsym:∀ i j,A i j=A j i) (x:V->ℝ) (p:V) (t:ℝ):
  aF A (dc x p t)=
   aF A x-t*degree A x p+t^2*A p p/2:=by
 classical
 let z:V->ℝ:=fun i=> if i=p then 1 else 0
 have hw (i:V):dc x p t i=x i-t*z i:=by
  by_cases hip:i=p<;> simp [dc,z,hip]
 have hcrossLeft:
   (∑ i,∑ j,A i j*z i*x j)=degree A x p:=by
  calc
   _=∑ i,if i=p then degree A x i else 0:=by
    apply sum_congr rfl
    intro i _
    by_cases hip:i=p
    ·simp [z,hip,degree]
    ·simp [z,hip]
   _=degree A x p:=by simp
 have hcrossRight:
   (∑ i,∑ j,A i j*x i*z j)=degree A x p:=by
  calc
   _=∑ i,A i p*x i:=by
    apply sum_congr rfl
    intro i _
    simp [z]
   _=∑ i,A p i*x i:=by
    apply sum_congr rfl
    intro i _
    rw [hAsym i p]
   _=degree A x p:=by rfl
 have hdiag:(∑ i,∑ j,A i j*z i*z j)=A p p:=by
  calc
   _=∑ i,A i p*z i:=by
    apply sum_congr rfl
    intro i _
    simp [z]
   _=A p p:=by simp [z]
 have hexpand:
   (∑ i,∑ j,A i j*(x i-t*z i)*(x j-t*z j))=
    (∑ i,∑ j,A i j*x i*x j)-
    t*(∑ i,∑ j,A i j*z i*x j)-
    t*(∑ i,∑ j,A i j*x i*z j)+
    t^2*(∑ i,∑ j,A i j*z i*z j):=by
  calc
   _=∑ i,∑ j,
     (A i j*x i*x j-t*(A i j*z i*x j)-
      t*(A i j*x i*z j)+t^2*(A i j*z i*z j)):=by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
   _=_:=by simp only [sum_add_distrib,sum_sub_distrib,mul_sum]
 unfold aF
 simp_rw [hw]
 rw [hexpand,hcrossLeft,hcrossRight,hdiag]
 ring
theorem iq (A:V->V->ℝ)
  (hAsym:∀ i j,A i j=A j i) (x:V->ℝ) (p:V) (s t:ℝ):
  ay A s (dc x p t)-ay A s x=
   t*((∑ i,x i)-s-degree A x p)+t^2*(A p p-1)/2:=by
 rw [ay,ay,
  jR A hAsym x p t,mz]
 ring
theorem el (A:V->V->ℝ)
  (hAsym:∀ i j,A i j=A j i)
  (x:V->ℝ) (p:V) (s:ℝ)
  (hmax:∀ᶠ t in 𝓝[>] (0:ℝ),
   ay A s (dc x p t)<=ay A s x):
  (∑ i,x i)-s<=degree A x p:=by
 let a:=(∑ i,x i)-s-degree A x p
 let b:=(A p p-1)/2
 have hpoly (t:ℝ):
   ay A s (dc x p t)-ay A s x=
    t*a+t^2*b:=by
  simpa only [a,b,mul_div_assoc] using iq A hAsym x p s t
 have hquad:∀ᶠ t in 𝓝[>] (0:ℝ),t*a+t^2*b<=0:=
  hmax.mono (fun t ht=> by rw [←hpoly t];linarith)
 have hgt:∀ᶠ t in 𝓝[>] (0:ℝ),0< t:=self_mem_nhdsWithin
 have hdiv:∀ᶠ t in 𝓝[>] (0:ℝ),a+t*b<=0:=by
  filter_upwards [hquad,hgt] with t hq ht
  have hfactor:t*(a+t*b)=t*a+t^2*b:=by ring
  rw [←hfactor] at hq
  exact nonpos_of_mul_nonpos_right hq ht
 have hlim:Tendsto (fun t:ℝ=> a+t*b) (𝓝[>] (0:ℝ)) (𝓝 a):=by
  have hc:ContinuousAt (fun t:ℝ=> a+t*b) 0:=by fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
 have ha:a<=0:=le_of_tendsto hlim hdiv
 dsimp [a] at ha
 linarith
end Quadratic
end Erdos809
namespace Erdos809
open Set
variable {V C:Type*}
def ey (K:C->Finset V) (s:C->ℝ) (B:ℝ):Set (V->ℝ):=
 Set.Icc (fun _=> 0) (fun _=> B)∩
  {x | ∀ c,∑ i∈K c,x i<=s c}
theorem kC (K:C->Finset V) (s:C->ℝ) (B:ℝ):
  IsCompact (ey K s B):=by
 classical
 have hconstraints:IsClosed {x:V->ℝ | ∀ c,∑ i∈K c,x i<=s c}:=by
  have hi:IsClosed (⋂ c,{x:V->ℝ | ∑ i∈K c,x i<=s c}):=
   isClosed_iInter fun c=>
   isClosed_le
    (continuous_finsetSum (K c) (fun i _=> continuous_apply i))
    continuous_const
  simpa only [Set.iInter_ofPred] using hi
 exact isCompact_Icc.inter_right hconstraints
theorem ke (K:C->Finset V) (s:C->ℝ) (B:ℝ)
  (f:(V->ℝ)->ℝ) (hf:Continuous f)
  (hne:(ey K s B).Nonempty):
  ∃ x∈ey K s B,∀ y∈ey K s B,f y<=f x:=by
 obtain ⟨x,hx,hmax⟩:=
  (kC K s B).exists_isMaxOn hne hf.continuousOn
 exact ⟨x,hx,fun y hy=> hmax hy⟩
section Support
variable [Fintype V] [DecidableEq V]
open Finset Classical
def bR (x:V->ℝ) (p:V) (δ:ℝ) (i:V):ℝ:=
 x i+if i=p then δ else 0
theorem kT (x:V->ℝ) (p:V) (δ:ℝ):
  av (bR x p δ)=av x+δ:=by
 classical
 unfold av bR
 rw [Finset.sum_add_distrib]
 simp
theorem iR (A:V->V->Prop)
  (x:V->ℝ) (p:V) (δ:ℝ) (i:V):
  ao A (bR x p δ) i=
   ao A x i+if A i p then δ else 0:=by
 classical
 calc
  ao A (bR x p δ) i=
    ao A x i+∑ j:V,if j=p then (if A i j then δ else 0) else 0:=by
   unfold ao bR
   rw [←Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro j _
   split_ifs<;> ring
  _=ao A x i+if A i p then δ else 0:=by simp
theorem h6 (A:V->V->Prop)
  (hA:Std.Symm A) (x:V->ℝ) (p:V) (δ:ℝ):
  ah A (bR x p δ)=
   ah A x+δ*ao A x p+
    (if A p p then δ^2/2 else 0):=by
 classical
 let e:V->ℝ:=fun i=> if i=p then δ else 0
 let b:V->ℝ:=fun i=> if A i p then δ else 0
 have hbump (i:V):bR x p δ i=x i+e i:=rfl
 have hdegree (i:V):ao A (bR x p δ) i=
   ao A x i+b i:=iR A x p δ i
 have hcross1:(∑ i:V,e i*ao A x i)=
   δ*ao A x p:=by simp [e]
 have hcross2:(∑ i:V,x i*b i)=
   δ*ao A x p:=by
  unfold ao
  rw [mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [b]
  rw [show A i p↔A p i from ⟨hA.symm i p,hA.symm p i⟩]
  split_ifs<;> ring
 have hquad:(∑ i:V,e i*b i)=
   if A p p then δ^2 else 0:=by
  simp only [e,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  simp [b,pow_two]
 unfold ah
 simp_rw [hbump,hdegree]
 calc
  (1/2:ℝ)*∑ i:V,(x i+e i)*(ao A x i+b i)=
    (1/2:ℝ)*((∑ i:V,x i*ao A x i)+
     (∑ i:V,x i*b i)+
     (∑ i:V,e i*ao A x i)+
     (∑ i:V,e i*b i)):=by
   congr 1
   simp only [←Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro i _
   ring
  _=(1/2:ℝ)*∑ i:V,x i*ao A x i+
     δ*ao A x p+(if A p p then δ^2/2 else 0):=by
   rw [hcross1,hcross2,hquad]
   split_ifs<;> ring
theorem jX (A:V->V->Prop)
  (hA:Std.Symm A) (s:ℝ) (x:V->ℝ) (p:V) (δ:ℝ):
  aG A s (bR x p δ)=
   aG A s x+δ*(ao A x p-(av x-s))+
    (if A p p then 0 else-(δ^2/2)):=by
 rw [aG,h6 A hA,
  kT]
 unfold aG
 split_ifs<;> ring
theorem gM (A:V->V->Prop)
  (hA:Std.Symm A) (s:ℝ) (x:V->ℝ) (p:V) (δ:ℝ)
  (hloop:¬ A p p):
  aG A s (bR x p δ)=
   aG A s x+δ*(ao A x p-(av x-s))-
    δ^2/2:=by
 rw [jX A hA]
 simp [hloop]
 ring
def aY (x:V->ℝ) (p:V) (b:ℝ) (i:V):ℝ:=
 if i=p then b else x i
omit [Fintype V] in
theorem gD (x:V->ℝ) (p:V) (b:ℝ)
  (hx:∀ i,0<=x i) (hb:0<=b):
  ∀ i,0<=aY x p b i:=by
 intro i
 by_cases hip:i=p
 ·simpa [aY,hip] using hb
 ·simpa [aY,hip] using hx i
omit [Fintype V] in
theorem eC (x:V->ℝ) (p:V) (b:ℝ)
  (hb:b<=x p) (K:Finset V):
  ag (aY x p b) K<=ag x K:=by
 classical
 unfold ag
 apply Finset.sum_le_sum
 intro i _
 by_cases hip:i=p
 ·subst i
  simpa [aY] using hb
 ·simp [aY,hip]
omit [Fintype V] in
theorem gz (x:V->ℝ) (p:V) (b:ℝ):
  bR x p (b-x p)=aY x p b:=by
 funext i
 by_cases hip:i=p
 ·subst i
  simp [bR,aY]
 ·simp [bR,aY,hip]
theorem eD
  (A:V->V->Prop) (x:V->ℝ) (hx:∀ i,0<=x i)
  (p:V) (hloop:¬ A p p):
  ao A x p+x p<=av x:=by
 classical
 have hpoint:(∑ j:V,if j=p then x p else 0)=x p:=by simp
 calc
  ao A x p+x p=
    ∑ j:V,((if A p j then x j else 0)+(if j=p then x p else 0)):=by
   rw [Finset.sum_add_distrib,hpoint]
   rfl
  _<=∑ j:V,x j:=by
   apply Finset.sum_le_sum
   intro j _
   by_cases hj:j=p
   ·subst j
    simp [hloop]
   ·by_cases hAj:A p j
    ·simp [hj,hAj]
    ·simpa [hj,hAj] using hx j
  _=av x:=rfl
omit [Fintype V] [DecidableEq V] in
theorem i6 (A:V->V->Prop) (s:ℝ)
  (x:V->ℝ) (p:V)
  (hcap:∀ K:Finset V,aq A K->ag x K<=s)
  (hp:s< x p):¬ A p p:=by
 intro hloop
 have hsingle:aq A {p}:=by
  intro i hi j hj
  have hi':i=p:=by simpa using hi
  have hj':j=p:=by simpa using hj
  subst i
  subst j
  exact ⟨⟨p,hloop,hloop⟩,⟨p,p,hloop,hloop,hloop⟩⟩
 have hbound:=hcap {p} hsingle
 simp only [ag,Finset.sum_singleton] at hbound
 linarith
theorem eu
  (A:V->V->Prop) (hA:Std.Symm A) (s B:ℝ)
  (x:V->ℝ) (hx:∀ i,0<=x i)
  (p:V) (hloop:¬ A p p) (hBs:s< B) (hpB:B< x p):
  aG A s x< aG A s (bR x p (B-x p)):=by
 have hd:=eD A x hx p hloop
 have hdelta:0< x p-B:=by linarith
 have hgap:0< B-s:=by linarith
 rw [gM A hA s x p (B-x p) hloop]
 nlinarith [mul_pos hdelta hgap,sq_nonneg (x p-B)]
theorem cO
  (A:V->V->Prop) (hA:Std.Symm A) (s B:ℝ)
  (x:V->ℝ) (hx:∀ i,0<=x i)
  (hcap:∀ K:Finset V,aq A K->ag x K<=s)
  (p:V) (hBs:s< B) (hpB:B< x p):
  aG A s x< aG A s (aY x p B):=by
 have hloop:=i6 A s x p hcap (lt_trans hBs hpB)
 rw [←gz]
 exact eu A hA s B x hx p hloop hBs hpB
end Support
end Erdos809
namespace Erdos809
open Finset Filter
open scoped Topology
variable {V:Type*} [Fintype V] [DecidableEq V]
def bh (A:V->V->Prop) (s:ℝ) (x:V->ℝ):Prop:=
 (∀ i,0<=x i)/\
  (∀ K:Finset V,aq A K->ag x K<=s)
theorem f1 (A:V->V->Prop) (hA:Std.Symm A)
  (s B:ℝ) (hB0:0<=B) (hBs:s< B)
  (x:V->ℝ) (hfeasible:bh A s x):
  ∃ y:V->ℝ,bh A s y/\(∀ i,y i<=B)/\
   aG A s x<=aG A s y:=by
 suffices h:∀ S:Finset V,∃ y:V->ℝ,
   bh A s y/\(∀ i∈S,y i<=B)/\
    aG A s x<=aG A s y by
  obtain ⟨y,hy,hbound,hobj⟩:=h Finset.univ
  exact ⟨y,hy,fun i=> hbound i (Finset.mem_univ i),hobj⟩
 intro S
 induction S using Finset.induction_on with
 | empty=>
   exact ⟨x,hfeasible,by simp,le_refl _⟩
 | @insert p S hpS ih=>
   obtain ⟨y,hy,hbound,hobj⟩:=ih
   by_cases hpB:y p<=B
   ·refine ⟨y,hy,?_,hobj⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiS
    ·exact hpB
    ·exact hbound i hiS
   ·have hpB':B< y p:=lt_of_not_ge hpB
    let z:=aY y p B
    have hz:bh A s z:=by
     constructor
     ·exact gD y p B hy.1 hB0
     ·intro K hK
      exact (eC y p B (le_of_lt hpB') K).trans
       (hy.2 K hK)
    have hbetter:aG A s y< aG A s z:=
     cO A hA s B y hy.1 hy.2 p hBs hpB'
    refine ⟨z,hz,?_,hobj.trans (le_of_lt hbetter)⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiS
    ·simp [z,aY]
    ·by_cases hip:i=p
     ·subst i
      simp [z,aY]
     ·simpa [z,aY,hip] using hbound i hiS
omit [Fintype V] in
theorem ma (x:V->ℝ) (p:V) (t:ℝ)
  (K:Finset V):
  ag (dc x p t) K=
   ag x K-if p∈K then t else 0:=by
 classical
 simp only [ag,dc,Finset.sum_sub_distrib,Finset.sum_ite_eq']
omit [DecidableEq V] in
theorem bu (A:V->V->Prop)
  (s:ℝ) (x:V->ℝ):
  ay (a9 A) s x=aG A s x:=by
 unfold ay aG av
 rw [c0]
omit [DecidableEq V] in
theorem lv (A:V->V->Prop) (s:ℝ):
  Continuous (aG A s:(V->ℝ)->ℝ):=by
 have heq:(aG A s:(V->ℝ)->ℝ)=
   ay (a9 A) s:=by
  funext x
  exact (bu A s x).symm
 rw [heq]
 unfold ay aF
 fun_prop
omit [Fintype V] in
theorem iV (A:V->V->Prop)
  (s:ℝ) (x:V->ℝ) (hfeasible:bh A s x)
  (p:V) (hp:0< x p):
  ∀ᶠ t in 𝓝[>] (0:ℝ),bh A s (dc x p t):=by
 have hsmall:∀ᶠ t in 𝓝[>] (0:ℝ),t< x p:=
  eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hp)
 have hpos:∀ᶠ t in 𝓝[>] (0:ℝ),0< t:=self_mem_nhdsWithin
 filter_upwards [hsmall,hpos] with t htSmall htPos
 constructor
 ·intro i
  by_cases hip:i=p
  ·subst i
   simp only [dc,↓reduceIte,sub_nonneg]
   exact le_of_lt htSmall
  ·simpa [dc,hip] using hfeasible.1 i
 ·intro K hK
  rw [ma]
  by_cases hpK:p∈K
  ·simp only [hpK,ite_true]
   have hbound:=hfeasible.2 K hK
   linarith
  ·simpa [hpK] using hfeasible.2 K hK
theorem kL (A:V->V->Prop) (hA:Std.Symm A)
  (s:ℝ) (x:V->ℝ) (hfeasible:bh A s x)
  (hmax:∀ y,bh A s y->aG A s y<=aG A s x):
  ∀ p,0< x p->av x-s<=ao A x p:=by
 intro p hp
 have hnear:=iV A s x hfeasible p hp
 have hmaxNear:∀ᶠ t in 𝓝[>] (0:ℝ),
   ay (a9 A) s (dc x p t)<=
    ay (a9 A) s x:=
  hnear.mono (fun t ht=> by
   rw [bu,
    bu]
   exact hmax _ ht)
 have hdegree:=el
  (a9 A) (gV A hA) x p s hmaxNear
 simpa only [av,cJ] using hdegree
theorem jS (A:V->V->Prop) (hA:Std.Symm A)
  (s:ℝ) (hs:0< s) (x:V->ℝ)
  (hfeasible:bh A s x)
  (hmax:∀ y,bh A s y->aG A s y<=aG A s x)
  (hdefect:0< aG A s x):False:=by
 have hlower:=kL A hA s x hfeasible hmax
 have hdegree:=iB A hA x hfeasible.1 s hlower hfeasible.2
 have hW:=fh A x hfeasible.1 s hs
  hdefect hdegree
 have hWpos:0< av x:=by
  have hgt:=cB A x hfeasible.1 s hs hdefect
  linarith
 obtain ⟨p,hp,hpTight⟩:=
  fn A hA x hfeasible.1 s
   hfeasible.2 hWpos hW
 have hbound:∀ K∈cE A,(∑ i∈K,x i)<=s:=by
  intro K hK
  exact hfeasible.2 K ((mem_allJointCliques A K).mp hK)
 have htight:∀ K∈cE A,
   (∑ i∈K,x i)=s->p∈K:=by
  intro K hK heq
  exact hpTight K hK heq
 have hnear:=b5
  x p s (cE A) hfeasible.1 hp hbound htight
 have hmaxNear:∀ᶠ t in 𝓝[>] (0:ℝ),
   ay (a9 A) s (aC x p s t)<=
    ay (a9 A) s x:=
  hnear.mono (fun t ht=> by
   rw [bu,
    bu]
   exact hmax _ ⟨ht.2.1,fun K hK=>
    ht.2.2 K ((mem_allJointCliques A K).mpr hK)⟩)
 have hstationary:=d0
  (a9 A) (gV A hA) x p s hmaxNear
 rw [c0,cJ] at hstationary
 change 2*ah A x-(av x-s)*av x<=
  s*(ao A x p-(av x-s)) at hstationary
 exact gx A x hfeasible.1 s hs hdefect
  hdegree p hstationary
theorem jk (A:V->V->Prop) (hA:Std.Symm A)
  (x:V->ℝ) (hx:∀ i,0<=x i) (s:ℝ) (hs:0< s)
  (hcap:∀ K:Finset V,aq A K->ag x K<=s):
  ah A x<=(s^2+(av x-s)^2)/2:=by
 by_contra hnot
 have hfeasible:bh A s x:=⟨hx,hcap⟩
 have hdefect:0< aG A s x:=by
  unfold aG
  linarith
 let B:ℝ:=s+1
 have hB0:0<=B:=by dsimp [B];linarith
 have hBs:s< B:=by dsimp [B];linarith
 obtain ⟨x₀,hx₀,hx₀B,_⟩:=
  f1 A hA s B hB0 hBs x hfeasible
 let Clique:={K:Finset V//aq A K}
 let Kmap:Clique->Finset V:=fun c=> c.val
 let cap:Clique->ℝ:=fun _=> s
 have hmem (y:V->ℝ):
   y∈ey Kmap cap B↔
    bh A s y/\∀ i,y i<=B:=by
  constructor
  ·rintro ⟨hbox,hconstraints⟩
   refine ⟨⟨?_,?_⟩,?_⟩
   ·intro i
    exact hbox.1 i
   ·intro K hK
    exact hconstraints ⟨K,hK⟩
   ·intro i
    exact hbox.2 i
  ·rintro ⟨hy,hbound⟩
   exact ⟨⟨fun i=> hy.1 i,fun i=> hbound i⟩,
    fun c=> hy.2 c.val c.property⟩
 have hne:(ey Kmap cap B).Nonempty:=
  ⟨x₀,(hmem x₀).mpr ⟨hx₀,hx₀B⟩⟩
 obtain ⟨z,hzBox,hmaxBox⟩:=
  ke Kmap cap B (aG A s)
   (lv A s) hne
 have hz:bh A s z:=((hmem z).mp hzBox).1
 have hmax:∀ y,bh A s y->
   aG A s y<=aG A s z:=by
  intro y hy
  obtain ⟨y',hy',hy'B,hbetter⟩:=
   f1 A hA s B hB0 hBs y hy
  exact hbetter.trans (hmaxBox y' ((hmem y').mpr ⟨hy',hy'B⟩))
 have hzDefect:0< aG A s z:=
  lt_of_lt_of_le hdefect (hmax x hfeasible)
 exact jS A hA s hs z hz hmax hzDefect
theorem gE (A:V->V->Prop) (hA:Std.Symm A)
  (x:V->ℝ) (hx:∀ i,0<=x i)
  (hQ:av x^2/4< ah A x):
  ∃ K:Finset V,aq A K/\
   av x/2+
    Real.sqrt (ah A x-av x^2/4)<=ag x K:=by
 classical
 have hWnonneg:0<=av x:=by
  unfold av
  exact Finset.sum_nonneg (fun i _=> hx i)
 have hQupper:=dR A x hx
 have hWpos:0< av x:=by nlinarith
 have hall:(cE A).Nonempty:=by
  refine ⟨∅,?_⟩
  simp [aq]
 obtain ⟨K,hK,hKmax⟩:=
  Finset.exists_max_image (cE A) (ag x) hall
 let M:=ag x K
 have hcap:∀ L:Finset V,aq A L->ag x L<=M:=by
  intro L hL
  exact hKmax L ((mem_allJointCliques A L).mpr hL)
 have hMgt:av x/2< M:=by
  by_contra hnot
  have hMle:M<=av x/2:=le_of_not_gt hnot
  have hhalfCap:∀ L:Finset V,aq A L->
    ag x L<=av x/2:=by
   intro L hL
   exact (hcap L hL).trans hMle
  have hhalf:=jk A hA x hx (av x/2)
   (by linarith) hhalfCap
  nlinarith
 have hMpos:0< M:=by linarith
 have hbound:=jk A hA x hx M hMpos hcap
 have hdelta:0<=ah A x-av x^2/4:=by
  linarith
 have hsqrt:=Real.sq_sqrt hdelta
 have hsqrt_nonneg:=Real.sqrt_nonneg
  (ah A x-av x^2/4)
 have htarget:av x/2+
   Real.sqrt (ah A x-av x^2/4)<=M:=by
  nlinarith
 exact ⟨K,(mem_allJointCliques A K).mp hK,htarget⟩
end Erdos809
namespace Erdos809
variable {V:Type*} [Fintype V] [DecidableEq V]
def aO (w:V->ℝ) (K:Finset V) (i:V):ℝ:=
 if i∈K then 0 else w i
theorem fb
  (A:V->V->Prop) (hA:Std.Symm A)
  (w:V->ℝ) (hw:∀ i,0<=w i) (hwt:av w=1)
  (K:Finset V) (hK:aq A K)
  (hm:(1/2:ℝ)<=ag w K)
  (hu:0< 1-ag w K)
  (d:Sym2 V->ℝ) (z:Finset (Sym2 V)->ℝ)
  (hz:∀ I,0<=z I)
  (hsupport:∀ I,¬ aM (J23 A hA) I->z I=0)
  (hcover:∀ e,aP z e=d e)
  (hcut:∀ c:aH A K,d c.mf=aT w c)
  (hdecomp:ah A w=
   (∑ e∈bp A K,d e)+
   (∑ e:aH A K,aT w e)+
   ah A (aO w K)):
  ah A w-aA z<=
   (1-ag w K)/4:=by
 classical
 let m:ℝ:=ag w K
 let u:ℝ:=1-m
 let c:ℝ:=ah A (aO w K)
 let b:ℝ:=∑ e:aH A K,aT w e
 let κ:ℝ:=∑ e∈bp A K,d e
 let zcut:Finset (aH A K)->ℝ:=
  bb (aH.mf (A:=A) (K:=K)) z
 have hmpos:0< m:=by dsimp [m] at*;linarith
 have hmu:m+u=1:=by dsimp [u];ring
 have hmgeu:u<=m:=by linarith
 have hsplit:=iO A hA K hK w d z hz hsupport hcover hcut
 have hcost:κ+aA zcut<=aA z:=hsplit.2.2.2
 have hcutq:b-aA zcut<=m*u/4:=
  lK A hA w hw hwt K hK hmpos hu zcut
   hsplit.1 hsplit.2.1 hsplit.2.2.1
 have hWout:av (aO w K)=u:=by
  have h:=Finset.sum_add_sum_compl K w
  have hcomp:(∑ i∈Kᶜ,w i)=u:=by
   dsimp [u,m,av,ag] at*
   linarith
  unfold av aO
  have hfilter:Finset.univ.filter (fun i:V=> i∉K)=Kᶜ:=by
   ext i
   simp
  rw [Finset.sum_ite,Finset.filter_univ_mem,hfilter]
  simpa using hcomp
 have hwout (i:V):0<=aO w K i:=by
  by_cases hi:i∈K
  ·simp [aO,hi]
  ·simp [aO,hi,hw i]
 have hbound:c+(b-aA zcut)<=u/4:=by
  by_cases hc:c<=u^2/4
  ·exact k1 hmu hc hcutq
  ·have hcgt:u^2/4< c:=lt_of_not_ge hc
   obtain ⟨L₀,hL₀,hLm₀⟩:=gE A hA
    (aO w K) hwout (by simpa [c,hWout] using hcgt)
   let L:Finset V:=L₀.filter (fun i=> i∉K)
   have hLK:L⊆Kᶜ:=by
    intro i hi
    exact Finset.mem_compl.mpr (Finset.mem_filter.mp hi).2
   have hLsub:L⊆L₀:=Finset.filter_subset _ _
   have hLclique:(bD A hA).IsClique (L:Set V):=by
    intro i hi j hj hne
    have hij:=hL₀ i (hLsub hi) j (hLsub hj)
    exact ⟨hne,Or.inl hij.1⟩
   have hLmass:ag w L=
     ag (aO w K) L₀:=by
    unfold ag aO
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero,zero_add]
    congr 1
   have hLm:u/2+Real.sqrt (c-u^2/4)<=ag w L:=by
    rw [hLmass]
    simpa [c,hWout] using hLm₀
   have hcutL:u*(b-aA zcut)<=
     m*ag w L*(u-ag w L):=
    l8 A hA w hw hwt K hK hmpos hu zcut
     hsplit.1 hsplit.2.1 hsplit.2.2.1 L hLK hLclique
     (by have hsqrt:=Real.sqrt_nonneg (c-u^2/4);linarith)
   exact i5 hmu hu hmgeu (le_of_lt hcgt) hLm hcutL
 dsimp [κ,b,c] at hcost hbound hdecomp
 dsimp [m,u] at hbound ⊢
 linarith
theorem eH
  (A:V->V->Prop) (hA:Std.Symm A)
  (w:V->ℝ) (hw:∀ i,0<=w i) (hwt:av w=1)
  (K:Finset V) (hK:aq A K)
  (hm:(1/2:ℝ)<=ag w K)
  (d:Sym2 V->ℝ) (z:Finset (Sym2 V)->ℝ)
  (hz:∀ I,0<=z I)
  (hsupport:∀ I,¬ aM (J23 A hA) I->z I=0)
  (hcover:∀ e,aP z e=d e)
  (hcut:∀ c:aH A K,d c.mf=aT w c)
  (hdecomp:ah A w=
   (∑ e∈bp A K,d e)+
   (∑ e:aH A K,aT w e)+
   ah A (aO w K)):
  ah A w-aA z<=
   (1-ag w K)/4:=by
 classical
 by_cases hu:0< 1-ag w K
 ·exact fb A hA w hw hwt
   K hK hm hu d z hz hsupport hcover hcut hdecomp
 have hmle:ag w K<=1:=by
  calc
   ag w K<=av w:=by
    unfold ag av
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
     (fun i _ _=> hw i)
   _=1:=hwt
 have hmone:ag w K=1:=by linarith
 have hcomp:(∑ i∈Kᶜ,w i)=0:=by
  have h:=Finset.sum_add_sum_compl K w
  unfold ag at hmone
  unfold av at hwt
  linarith
 have hout (i:V) (hi:i∉K):w i=0:=by
  have hi':i∈Kᶜ:=Finset.mem_compl.mpr hi
  exact (Finset.sum_eq_zero_iff_of_nonneg
   (fun j (_:j∈Kᶜ)=> hw j)).mp hcomp i hi'
 have hbzero:(∑ e:aH A K,aT w e)=0:=by
  apply Finset.sum_eq_zero
  intro e _
  unfold aT
  rw [hout e.1.2 e.2.2.1]
  ring
 have hwoutzero:aO w K=fun _=> 0:=by
  funext i
  by_cases hi:i∈K
  ·simp [aO,hi]
  ·simp [aO,hi,hout i hi]
 have hczero:ah A (aO w K)=0:=by
  rw [hwoutzero]
  simp [ah,ao]
 have hsplit:=iO A hA K hK w d z hz hsupport hcover hcut
 have hcutcost0:0<=aA
   (bb (aH.mf (A:=A) (K:=K)) z):=by
  unfold aA
  exact Finset.sum_nonneg (fun J _=> hsplit.1 J)
 have hcost:=hsplit.2.2.2
 rw [hbzero,hczero] at hdecomp
 rw [hmone]
 linarith
theorem ju
  (A:V->V->Prop) (hA:Std.Symm A)
  (w:V->ℝ) (hw:∀ i,0<=w i) (hwt:av w=1)
  (d:Sym2 V->ℝ) (z:Finset (Sym2 V)->ℝ)
  (hz:∀ I,0<=z I)
  (hsupport:∀ I,¬ aM (J23 A hA) I->z I=0)
  (hcover:∀ e,aP z e=d e)
  (hcut:∀ K:Finset V,aq A K->
   ∀ c:aH A K,d c.mf=aT w c)
  (hdecomp:∀ K:Finset V,aq A K->
   ah A w=
    (∑ e∈bp A K,d e)+
    (∑ e:aH A K,aT w e)+
    ah A (aO w K))
  (hQ:(1/4:ℝ)< ah A w):
  (1/8:ℝ)< aA z:=by
 have hQ':av w^2/4< ah A w:=by
  rw [hwt]
  simpa using hQ
 obtain ⟨K,hK,hmass⟩:=gE A hA w hw hQ'
 have hm:(1/2:ℝ)<=ag w K:=by
  rw [hwt] at hmass
  have hsqrt:=Real.sqrt_nonneg
   (ah A w-av w^2/4)
  rw [hwt] at hsqrt
  linarith
 have hbound:=eH
  A hA w hw hwt K hK hm d z hz hsupport hcover
  (hcut K hK) (hdecomp K hK)
 linarith
end Erdos809
namespace Erdos809
theorem l2 {V:Type*} [DecidableEq V]
  (s:Finset V) (F:Sym2 V->ℝ):
  (∑ e∈s.sym2,if e.IsDiag then F e/2 else F e)=
   (∑ i∈s,∑ j∈s,F s(i,j))/2:=by
 induction s using Finset.induction with
 | empty=> simp
 | @insert a s ha ih=>
  rw [←Finset.cons_eq_insert a s ha,Finset.sym2_cons]
  simp only [Finset.sum_disjUnion,Finset.sum_map,Finset.sum_cons]
  simp only [Sym2.mkEmbedding_apply,Sym2.mk_isDiag_iff,↓reduceIte]
  have hsum:
    (∑ x∈s,if a=x then F s(a,x)/2 else F s(a,x))=
     ∑ x∈s,F s(a,x):=by
   apply Finset.sum_congr rfl
   intro x hx
   simp [Ne.symm (ne_of_mem_of_not_mem hx ha)]
  rw [hsum,ih,Finset.sum_add_distrib]
  have hswap:(∑ x∈s,F s(x,a))=∑ x∈s,F s(a,x):=by
   apply Finset.sum_congr rfl
   intro x hx
   rw [Sym2.eq_swap]
  rw [hswap]
  ring
theorem fY {V:Type*} [Fintype V] [DecidableEq V]
  (F:Sym2 V->ℝ):
  (∑ e:Sym2 V,if e.IsDiag then F e/2 else F e)=
   (∑ i:V,∑ j:V,F s(i,j))/2:=by
 simpa only [Finset.sym2_univ] using
  l2 (Finset.univ:Finset V) F
end Erdos809
namespace Erdos809
variable {V:Type*} [Fintype V] [DecidableEq V]
noncomputable def ki (w:V->ℝ):Sym2 V->ℝ:=
 Sym2.lift ⟨fun a b=> if a=b then w a*w b/2 else w a*w b,
  by
   intro a b
   by_cases h:a=b
   ·subst b
    simp
   ·have h':b≠a:=Ne.symm h
    simp [h,h',mul_comm]⟩
omit [Fintype V] in
@[simp] theorem pairCapacity_mk (w:V->ℝ) (a b:V):
  ki w s(a,b)=
   if a=b then w a*w b/2 else w a*w b:=rfl
omit [Fintype V] in
theorem mB (w:V->ℝ) (hw:∀ i,0<=w i)
  (e:Sym2 V):0<=ki w e:=by
 induction e using Sym2.ind with
 | _ a b=>
  simp only [pairCapacity_mk]
  split_ifs
  ·exact div_nonneg (mul_nonneg (hw a) (hw b)) (by norm_num)
  ·exact mul_nonneg (hw a) (hw b)
noncomputable def bk (A:V->V->Prop) (hA:Std.Symm A)
  (w:V->ℝ) (e:Sym2 V):ℝ:=by
 classical
 exact if gT A hA e then ki w e else 0
omit [Fintype V] in
@[simp] theorem fullCapacity_mk (A:V->V->Prop) [DecidableRel A] (hA:Std.Symm A)
  (w:V->ℝ) (a b:V):
  bk A hA w s(a,b)=
   if A a b then (if a=b then w a*w b/2 else w a*w b) else 0:=by
 classical
 simp [bk,gT]
omit [Fintype V] in
theorem mD (A:V->V->Prop) (hA:Std.Symm A)
  (w:V->ℝ) (hw:∀ i,0<=w i) (e:Sym2 V):
  0<=bk A hA w e:=by
 classical
 unfold bk
 split_ifs
 ·exact mB w hw e
 ·exact le_refl _
noncomputable def bJ (A:V->V->Prop) (hA:Std.Symm A)
  (w:V->ℝ):Sym2 V->ℝ:=by
 classical
 exact Sym2.lift ⟨fun a b=> if A a b then w a*w b else 0,by
  intro a b
  by_cases hab:A a b
  ·have hba:=hA.symm a b hab
   simp [hab,hba,mul_comm]
  ·have hba:¬ A b a:=fun h=> hab (hA.symm b a h)
   simp [hab,hba]⟩
omit [Fintype V] in
theorem fm
  (A:V->V->Prop) (hA:Std.Symm A) (w:V->ℝ) (e:Sym2 V):
  bk A hA w e=
   if e.IsDiag then bJ A hA w e/2
   else bJ A hA w e:=by
 classical
 induction e using Sym2.ind with
 | _ a b=>
  by_cases heq:a=b
  ·subst b
   by_cases haa:A a a<;>
    simp [bJ,fullCapacity_mk,haa]
  ·by_cases hab:A a b<;>
    simp [bJ,fullCapacity_mk,Sym2.mk_isDiag_iff,
     hab,heq]
theorem dn
  (A:V->V->Prop) (hA:Std.Symm A) (w:V->ℝ):
  (∑ e:Sym2 V,bk A hA w e)=ah A w:=by
 classical
 have hordered:
   (∑ i:V,∑ j:V,bJ A hA w s(i,j))=
    ∑ i:V,w i*ao A w i:=by
  apply Finset.sum_congr rfl
  intro i _
  unfold ao
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij:A i j<;>
   simp [bJ,hij]
 calc
  (∑ e:Sym2 V,bk A hA w e)=
    ∑ e:Sym2 V,
     (if e.IsDiag then bJ A hA w e/2
      else bJ A hA w e):=by
   apply Finset.sum_congr rfl
   intro e _
   exact fm A hA w e
  _=(∑ i:V,∑ j:V,bJ A hA w s(i,j))/2:=
   fY (bJ A hA w)
  _=ah A w:=by
   rw [hordered]
   unfold ah
   ring
noncomputable def aS (A:V->V->Prop) (hA:Std.Symm A)
  (w:V->ℝ) (e:Sym2 V):ℝ:=by
 classical
 exact if cg A hA e then bk A hA w e else 0
omit [Fintype V] in
theorem jI (A:V->V->Prop) (hA:Std.Symm A)
  (w:V->ℝ) (hw:∀ i,0<=w i) (e:Sym2 V):
  0<=aS A hA w e:=by
 classical
 unfold aS
 split_ifs
 ·exact mD A hA w hw e
 ·exact le_refl _
omit [Fintype V] [DecidableEq V] in
theorem mO (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K) (e:Sym2 V)
  (he:cm A K e):cg A hA e:=by
 obtain ⟨a,ha,b,_,hab,rfl⟩:=he
 exact ⟨hab,a,Sym2.mem_mk_left a b,(hK a ha a ha).2⟩
omit [Fintype V] in
theorem mb (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K) (w:V->ℝ)
  (e:Sym2 V) (he:cm A K e):
  aS A hA w e=bk A hA w e:=by
 classical
 simp [aS,mO A hA K hK e he]
omit [Fintype V] in
theorem m8 (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K) (w:V->ℝ)
  (c:aH A K):
  aS A hA w c.mf=aT w c:=by
 classical
 have hactive:cg A hA c.mf:=by
  change cg A hA s(c.1.1,c.1.2)
  exact ⟨c.2.2.2,c.1.1,Sym2.mem_mk_left _ _,
   (hK c.1.1 c.2.1 c.1.1 c.2.1).2⟩
 have hne:c.1.1≠c.1.2:=by
  intro h
  exact c.2.2.1 (h ▸ c.2.1)
 unfold aS
 simp only [hactive,ite_true]
 simp [aH.mf,aT,fullCapacity_mk,c.2.2.2,hne]
noncomputable def md (A:V->V->Prop) (K:Finset V):
  Finset (Sym2 V):=by
 classical
 exact (Finset.univ:Finset (aH A K)).image aH.mf
theorem eQ (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (a b:V):
  s(a,b)∈md A K↔
   A a b/\((a∈K/\b∉K)\/(b∈K/\a∉K)):=by
 classical
 constructor
 ·intro h
  obtain ⟨c,_,hc⟩:=Finset.mem_image.mp h
  change s(c.1.1,c.1.2)=s(a,b) at hc
  rcases Sym2.eq_iff.mp hc with ⟨hca,hcb⟩ | ⟨hcb,hca⟩
  ·subst a;subst b
   exact ⟨c.2.2.2,Or.inl ⟨c.2.1,c.2.2.1⟩⟩
  ·subst a;subst b
   exact ⟨hA.symm _ _ c.2.2.2,Or.inr ⟨c.2.1,c.2.2.1⟩⟩
 ·rintro ⟨hab,hcut | hcut⟩
  ·let c:aH A K:=⟨(a,b),hcut.1,hcut.2,hab⟩
   exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩
  ·let c:aH A K:=⟨(b,a),hcut.1,hcut.2,hA.symm _ _ hab⟩
   exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,Sym2.eq_swap⟩
omit [Fintype V] [DecidableEq V] in
theorem fv (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (a b:V):
  cm A K s(a,b)↔A a b/\a∈K/\b∈K:=by
 constructor
 ·rintro ⟨i,hi,j,hj,hij,heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨hia,hjb⟩ | ⟨hib,hja⟩
  ·subst a;subst b
   exact ⟨hij,hi,hj⟩
  ·subst a;subst b
   exact ⟨hA.symm _ _ hij,hj,hi⟩
 ·rintro ⟨hab,ha,hb⟩
  exact ⟨a,ha,b,hb,hab,rfl⟩
omit [Fintype V] in
theorem m6 (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (w:V->ℝ) (c:aH A K):
  bk A hA w c.mf=aT w c:=by
 classical
 have hne:c.1.1≠c.1.2:=by
  intro h
  exact c.2.2.1 (h ▸ c.2.1)
 simp [aH.mf,aT,fullCapacity_mk,c.2.2.2,hne]
theorem jr (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K) (w:V->ℝ) (e:Sym2 V):
  bk A hA w e=
   (if e∈bp A K then aS A hA w e else 0)+
   (if e∈md A K then bk A hA w e else 0)+
   bk A hA (aO w K) e:=by
 classical
 induction e using Sym2.ind with
 | _ a b=>
  by_cases hab:A a b
  ·by_cases ha:a∈K
   ·by_cases hb:b∈K
    ·have hint:cm A K s(a,b):=
      (fv A hA K a b).mpr ⟨hab,ha,hb⟩
     have hact:=mb A hA K hK w s(a,b) hint
     simp [cw,hint,hact,eQ,
      hab,ha,hb,aO,fullCapacity_mk]
    ·have hne:a≠b:=by
      intro h
      exact hb (h ▸ ha)
     simp [cw,fv A hA K a b,
      eQ A hA K a b,hab,ha,hb,hne,
      aO,fullCapacity_mk]
   ·by_cases hb:b∈K
    ·have hne:a≠b:=by
      intro h
      exact ha (h ▸ hb)
     simp [cw,fv A hA K a b,
      eQ A hA K a b,hab,ha,hb,hne,
      aO,fullCapacity_mk]
    ·simp [cw,fv A hA K a b,
      eQ A hA K a b,hab,ha,hb,
      aO,fullCapacity_mk]
  ·simp [cw,fv A hA K a b,
    eQ A hA K a b,hab,fullCapacity_mk]
theorem kv (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (w:V->ℝ):
  (∑ e∈md A K,bk A hA w e)=
   ∑ c:aH A K,aT w c:=by
 classical
 have hinj:=aH.kr A K
 unfold md
 rw [Finset.sum_image (fun c _ d _ h=> hinj h)]
 apply Finset.sum_congr rfl
 intro c _
 exact m6 A hA K w c
theorem lF (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K) (w:V->ℝ):
  (∑ e:Sym2 V,bk A hA w e)=
   (∑ e∈bp A K,aS A hA w e)+
   (∑ c:aH A K,aT w c)+
   ∑ e:Sym2 V,bk A hA (aO w K) e:=by
 classical
 calc
  (∑ e:Sym2 V,bk A hA w e)=
    ∑ e:Sym2 V,
     ((if e∈bp A K then aS A hA w e else 0)+
     (if e∈md A K then bk A hA w e else 0)+
     bk A hA (aO w K) e):=by
      apply Finset.sum_congr rfl
      intro e _
      exact jr A hA K hK w e
  _=(∑ e∈bp A K,aS A hA w e)+
    (∑ e∈md A K,bk A hA w e)+
    ∑ e:Sym2 V,bk A hA (aO w K) e:=by
     rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
     simp only [←Finset.sum_filter]
     simp [bp]
  _=_:=by rw [kv A hA K w]
theorem lm (A:V->V->Prop) (hA:Std.Symm A)
  (K:Finset V) (hK:aq A K) (w:V->ℝ):
  ah A w=
   (∑ e∈bp A K,aS A hA w e)+
   (∑ c:aH A K,aT w c)+
   ah A (aO w K):=by
 rw [←dn A hA w,
  ←dn A hA (aO w K)]
 exact lF A hA K hK w
end Erdos809
namespace Erdos809
variable {V:Type*} [Fintype V] [DecidableEq V]
def aU (i:V) (z:Finset V->ℝ) (J:Finset V):ℝ:=
 if J.Nonempty then
  ∑ I:Finset V,if I.erase i=J then z I else 0
 else 0
theorem jU (i:V) (z:Finset V->ℝ)
  (hz:∀ I,0<=z I) (J:Finset V):
  0<=aU i z J:=by
 unfold aU
 split_ifs
 ·exact Finset.sum_nonneg (by intro I _;split_ifs<;> simp [hz])
 ·exact le_refl 0
theorem kK (i:V) (z:Finset V->ℝ):
  aA (aU i z)=
   ∑ I:Finset V,if (I.erase i).Nonempty then z I else 0:=by
 unfold aA aU
 calc
  (∑ J:Finset V,if J.Nonempty then
    ∑ I:Finset V,if I.erase i=J then z I else 0 else 0)=
    ∑ J:Finset V,∑ I:Finset V,
     if J.Nonempty/\I.erase i=J then z I else 0:=by
   apply Finset.sum_congr rfl
   intro J _
   by_cases hJ:J.Nonempty<;> simp [hJ]
  _=∑ I:Finset V,∑ J:Finset V,
     if J.Nonempty/\I.erase i=J then z I else 0:=Finset.sum_comm
  _=∑ I:Finset V,if (I.erase i).Nonempty then z I else 0:=by
   apply Finset.sum_congr rfl
   intro I _
   calc
    (∑ J:Finset V,if J.Nonempty/\I.erase i=J then z I else 0)=
      ∑ J:Finset V,
       if J=I.erase i then (if J.Nonempty then z I else 0) else 0:=by
     apply Finset.sum_congr rfl
     intro J _
     by_cases hJ:J=I.erase i<;>
      by_cases hne:J.Nonempty<;> simp [hJ,hne,eq_comm]
    _=_:=by simp
theorem jw (i:V) (z:Finset V->ℝ)
  (hz:∀ I,0<=z I):
  aA (aU i z)<=aA z:=by
 rw [kK]
 unfold aA
 apply Finset.sum_le_sum
 intro I _
 split_ifs
 ·exact le_refl _
 ·exact hz I
theorem io (i j:V) (z:Finset V->ℝ)
  (hji:j≠i):
  aP (aU i z) j=aP z j:=by
 unfold aP aU
 calc
  (∑ J:Finset V,if j∈J then
    (if J.Nonempty then
     ∑ I:Finset V,if I.erase i=J then z I else 0 else 0)
    else 0)=
    ∑ J:Finset V,∑ I:Finset V,
     if j∈J/\I.erase i=J then z I else 0:=by
   apply Finset.sum_congr rfl
   intro J _
   by_cases hj:j∈J
   ·have hJ:J.Nonempty:=⟨j,hj⟩
    simp [hj,hJ]
   ·simp [hj]
  _=∑ I:Finset V,∑ J:Finset V,
     if j∈J/\I.erase i=J then z I else 0:=Finset.sum_comm
  _=∑ I:Finset V,if j∈I then z I else 0:=by
   apply Finset.sum_congr rfl
   intro I _
   calc
    (∑ J:Finset V,if j∈J/\I.erase i=J then z I else 0)=
      if j∈I.erase i then z I else 0:=by
     calc
      _=∑ J:Finset V,
         if J=I.erase i then (if j∈J then z I else 0) else 0:=by
       apply Finset.sum_congr rfl
       intro J _
       by_cases hJ:J=I.erase i<;>
        by_cases hj:j∈J<;> simp [hJ,hj,eq_comm]
      _=_:=by simp
    _=_:=by simp [hji]
theorem gK (i:V) (z:Finset V->ℝ):
  aP (aU i z) i=0:=by
 unfold aP aU
 apply Finset.sum_eq_zero
 intro J _
 by_cases hi:i∈J
 ·have hJ:J.Nonempty:=⟨i,hi⟩
  simp only [hi,↓reduceIte,hJ]
  apply Finset.sum_eq_zero
  intro I _
  by_cases h:I.erase i=J
  ·exfalso
   rw [←h] at hi
   simp at hi
  ·simp [h]
 ·simp [hi]
theorem jv (H:SimpleGraph V) (i:V)
  (z:Finset V->ℝ)
  (hsupport:∀ I,¬ aM H I->z I=0)
  (J:Finset V) (hJ:¬ aM H J):
  aU i z J=0:=by
 unfold aU
 by_cases hne:J.Nonempty
 ·simp only [hne,↓reduceIte]
  apply Finset.sum_eq_zero
  intro I _
  by_cases hIJ:I.erase i=J
  ·have hnotI:¬ aM H I:=by
    intro hI
    apply hJ
    refine ⟨hne,?_⟩
    rw [←hIJ]
    exact hI.2.mono (by intro x hx;exact (Finset.mem_erase.mp hx).2)
   simp [hIJ,hsupport I hnotI]
  ·simp [hIJ]
 ·simp [hne]
def bn (i:V) (t:ℝ) (z:Finset V->ℝ)
  (J:Finset V):ℝ:=
 (1-t)*z J+t*aU i z J
theorem jM (i:V) (t:ℝ) (z:Finset V->ℝ)
  (hz:∀ I,0<=z I) (ht0:0<=t) (ht1:t<=1) (J:Finset V):
  0<=bn i t z J:=by
 unfold bn
 apply add_nonneg
 ·exact mul_nonneg (sub_nonneg.mpr ht1) (hz J)
 ·exact mul_nonneg ht0 (jU i z hz J)
theorem jm (H:SimpleGraph V) (i:V)
  (t:ℝ) (z:Finset V->ℝ)
  (hsupport:∀ I,¬ aM H I->z I=0)
  (J:Finset V) (hJ:¬ aM H J):
  bn i t z J=0:=by
 simp [bn,hsupport J hJ,
  jv H i z hsupport J hJ]
theorem jn (i:V) (t:ℝ) (z:Finset V->ℝ)
  (hz:∀ I,0<=z I) (ht0:0<=t):
  aA (bn i t z)<=aA z:=by
 have hc:=jw i z hz
 unfold aA bn at*
 simp only [Finset.sum_add_distrib,←Finset.mul_sum]
 nlinarith
theorem eS (i j:V) (t:ℝ)
  (z:Finset V->ℝ):
  aP (bn i t z) j=
   (1-t)*aP z j+t*aP (aU i z) j:=by
 unfold aP bn
 calc
  (∑ J:Finset V,if j∈J then
    (1-t)*z J+t*aU i z J else 0)=
    ∑ J:Finset V,
     ((if j∈J then (1-t)*z J else 0)+
      (if j∈J then t*aU i z J else 0)):=by
   apply Finset.sum_congr rfl
   intro J _
   split_ifs<;> ring
  _=(1-t)*(∑ J:Finset V,if j∈J then z J else 0)+
     t*(∑ J:Finset V,
      if j∈J then aU i z J else 0):=by
   rw [Finset.sum_add_distrib]
   simp only [Finset.mul_sum]
   congr 1<;> apply Finset.sum_congr rfl<;> intro J _<;> split_ifs<;> ring
theorem en (i j:V) (t:ℝ)
  (z:Finset V->ℝ) (hji:j≠i):
  aP (bn i t z) j=aP z j:=by
 rw [eS,
  io i j z hji]
 ring
theorem gF (i:V) (t:ℝ)
  (z:Finset V->ℝ):
  aP (bn i t z) i=(1-t)*aP z i:=by
 rw [eS,gK]
 ring
theorem mo (c d:ℝ)
  (hd:0<=d) (hdc:d<=c):
  ∃ t:ℝ,0<=t/\t<=1/\(1-t)*c=d:=by
 by_cases hc:c=0
 ·have hd0:d=0:=by linarith
  refine ⟨0,by norm_num,by norm_num,?_⟩
  simp [hc,hd0]
 ·have hcpos:0< c:=lt_of_le_of_ne (le_trans hd hdc) (Ne.symm hc)
  refine ⟨(c-d)/c,?_,?_,?_⟩
  ·exact div_nonneg (sub_nonneg.mpr hdc) hcpos.le
  ·exact (div_le_one hcpos).mpr (by linarith)
  ·field_simp
   ring
theorem iF
  (H:SimpleGraph V) (d:V->ℝ) (z:Finset V->ℝ)
  (hd:∀ i,0<=d i)
  (hz:∀ I,0<=z I)
  (hsupport:∀ I,¬ aM H I->z I=0)
  (hcover:∀ i,d i<=aP z i):
  ∃ z':Finset V->ℝ,
   (∀ I,0<=z' I)/\
   (∀ I,¬ aM H I->z' I=0)/\
   (∀ i,aP z' i=d i)/\
   aA z'<=aA z:=by
 have hpartial:∀ S:Finset V,∃ z':Finset V->ℝ,
   (∀ I,0<=z' I)/\
   (∀ I,¬ aM H I->z' I=0)/\
   (∀ j,j∈S->aP z' j=d j)/\
   (∀ j,j∉S->d j<=aP z' j)/\
   aA z'<=aA z:=by
  intro S
  induction S using Finset.induction_on with
  | empty=>
   refine ⟨z,hz,hsupport,?_,?_,le_refl _⟩
   ·intro j hj
    simp at hj
   ·intro j _
    exact hcover j
  | @insert i S hiS ih=>
   obtain ⟨z₀,hz₀,hsupp₀,hexact₀,hremain₀,hcost₀⟩:=ih
   obtain ⟨t,ht0,ht1,hscaled⟩:=
    mo (aP z₀ i) (d i) (hd i) (hremain₀ i hiS)
   let z₁:=bn i t z₀
   refine ⟨z₁,?_,?_,?_,?_,?_⟩
   ·exact jM i t z₀ hz₀ ht0 ht1
   ·exact jm H i t z₀ hsupp₀
   ·intro j hj
    by_cases hji:j=i
    ·subst j
     exact (gF i t z₀).trans hscaled
    ·have hjS:j∈S:=(Finset.mem_insert.mp hj).resolve_left hji
     rw [en i j t z₀ hji]
     exact hexact₀ j hjS
   ·intro j hj
    have hji:j≠i:=by
     intro h
     exact hj (by simp [h])
    have hjS:j∉S:=by
     intro h
     exact hj (Finset.mem_insert_of_mem h)
    rw [en i j t z₀ hji]
    exact hremain₀ j hjS
   ·exact (jn i t z₀ hz₀ ht0).trans hcost₀
 obtain ⟨z',hz',hsupp',hexact',_,hcost'⟩:=hpartial Finset.univ
 exact ⟨z',hz',hsupp',(by intro i;exact hexact' i (Finset.mem_univ i)),hcost'⟩
end Erdos809
namespace Erdos809
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem iK
  (A:V->V->Prop) (hA:Std.Symm A)
  (w:V->ℝ) (hw:∀ i,0<=w i) (hwt:av w=1)
  (d:Sym2 V->ℝ) (hd:∀ e,0<=d e)
  (z:Finset (Sym2 V)->ℝ)
  (hz:∀ I,0<=z I)
  (hsupport:∀ I,¬ aM (J23 A hA) I->z I=0)
  (hcover:∀ e,d e<=aP z e)
  (hcut:∀ K:Finset V,aq A K->
   ∀ c:aH A K,d c.mf=aT w c)
  (hdecomp:∀ K:Finset V,aq A K->
   ah A w=
    (∑ e∈bp A K,d e)+
    (∑ e:aH A K,aT w e)+
    ah A (aO w K))
  (hQ:(1/4:ℝ)< ah A w):
  (1/8:ℝ)< aA z:=by
 obtain ⟨z',hz',hsupp',hexact',hcost'⟩:=
  iF (J23 A hA) d z hd hz hsupport hcover
 have hstrict:=ju A hA w hw hwt d z'
  hz' hsupp' hexact' hcut hdecomp hQ
 exact lt_of_lt_of_le hstrict hcost'
end Erdos809
namespace Erdos809
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem jh
  (A:V->V->Prop) (hA:Std.Symm A)
  (w:V->ℝ) (hw:∀ i,0<=w i) (hwt:av w=1)
  (z:Finset (Sym2 V)->ℝ)
  (hz:∀ I,0<=z I)
  (hsupport:∀ I,¬ aM (J23 A hA) I->z I=0)
  (hcover:∀ e,aS A hA w e<=aP z e)
  (hQ:(1/4:ℝ)< ah A w):
  (1/8:ℝ)< aA z:=by
 apply iK A hA w hw hwt
  (aS A hA w) (jI A hA w hw)
  z hz hsupport hcover
 ·intro K hK c
  exact m8 A hA K hK w c
 ·intro K hK
  exact lm A hA K hK w
 ·exact hQ
end Erdos809
namespace Erdos809
variable {V Color:Type*} [Fintype V] [DecidableEq V]
def am (G:SimpleGraph V) (v:Fin 7->V):Prop:=
 ∀ i:Fin 7,G.Adj (v i) (v (i+1))
def aR (G:SimpleGraph V)
  (C:G.EdgeLabeling Color):Prop:=
 ∀ (v:Fin 7->V) (hv:am G v) (i j:Fin 7),
  s(v i,v (i+1))≠s(v j,v (j+1))->
   C.get (v i) (v (i+1)) (hv i)≠
    C.get (v j) (v (j+1)) (hv j)
def me (G:SimpleGraph V) (C:G.EdgeLabeling Color)
  (color:Color):Set (Sym2 V):=
 {e | ∃ he:e∈G.edgeSet,C ⟨e,he⟩=color}
omit [Fintype V] [DecidableEq V] in
theorem iL (G:SimpleGraph V)
  {e f:Sym2 V} (he:e∈G.edgeSet) (hf:f∈G.edgeSet)
  (hw:jF G.Adj e f):
  ∃ (v:Fin 7->V) (_hv:am G v),
   s(v 0,v (0+1))=e/\s(v 4,v (4+1))=f:=by
 obtain ⟨a,b,c,d,hae,hcf,⟨m,ham,hmc⟩,
  ⟨p,q,hbp,hpq,hqd⟩⟩:=hw
 have hab:G.Adj a b:=by
  apply G.mem_edgeSet.mp
  simpa only [hae] using he
 have hdc:G.Adj d c:=by
  apply G.mem_edgeSet.mp
  have hcd:G.Adj c d:=G.mem_edgeSet.mp (by simpa only [hcf] using hf)
  exact G.symm.symm c d hcd
 let v:Fin 7->V:=![a,b,p,q,d,c,m]
 have hv:am G v:=by
  intro i
  fin_cases i<;> simp [v,hab,hbp,hpq,hqd,hdc,
   G.symm.symm m c hmc,G.symm.symm a m ham]
 refine ⟨v,hv,?_,?_⟩
 ·simpa [v] using hae.symm
 ·simpa [v,Sym2.eq_swap] using hcf.symm
omit [Fintype V] [DecidableEq V] in
theorem kM (G:SimpleGraph V)
  (C:G.EdgeLabeling Color)
  (hC:aR G C) (color:Color):
  (J23 G.Adj G.symm).IsIndepSet (me G C color):=by
 intro e he f hf hne hconf
 obtain ⟨heG,hcolorE⟩:=he
 obtain ⟨hfG,hcolorF⟩:=hf
 obtain ⟨v,hv,hve,hvf⟩:=
  iL G heG hfG hconf.2.2.2
 have htypes:s(v 0,v (0+1))≠s(v 4,v (4+1)):=by
  rw [hve,hvf]
  exact hne
 have hrepeat:=hC v hv 0 4 htypes
 have hzero:C.get (v 0) (v (0+1)) (hv 0)=color:=by
  change C ⟨s(v 0,v (0+1)),hv 0⟩=color
  have hsub:(⟨s(v 0,v (0+1)),hv 0⟩:G.edgeSet)=⟨e,heG⟩:=
   Subtype.ext hve
  rw [hsub]
  exact hcolorE
 have hfour:C.get (v 4) (v (4+1)) (hv 4)=color:=by
  change C ⟨s(v 4,v (4+1)),hv 4⟩=color
  have hsub:(⟨s(v 4,v (4+1)),hv 4⟩:G.edgeSet)=⟨f,hfG⟩:=
   Subtype.ext hvf
  rw [hsub]
  exact hcolorF
 exact hrepeat (hzero.trans hfour.symm)
end Erdos809
namespace Erdos809
variable {E Color:Type*} [Fintype E] [DecidableEq E]
 [Fintype Color] [DecidableEq Color]
noncomputable def bo (P:Color->Finset E)
  (a:Color->ℝ) (I:Finset E):ℝ:=by
 classical
 exact if I.Nonempty then ∑ c:Color,if P c=I then a c else 0 else 0
omit [Fintype E] [DecidableEq Color] in
theorem jZ (P:Color->Finset E)
  (a:Color->ℝ) (ha:∀ c,0<=a c) (I:Finset E):
  0<=bo P a I:=by
 classical
 unfold bo
 split_ifs
 ·exact Finset.sum_nonneg (by intro c _;split_ifs<;> simp [ha])
 ·exact le_refl _
omit [Fintype E] [DecidableEq Color] in
theorem jB (H:SimpleGraph E)
  (P:Color->Finset E) (a:Color->ℝ)
  (hP:∀ c,(P c).Nonempty->aM H (P c))
  (I:Finset E) (hI:¬ aM H I):
  bo P a I=0:=by
 classical
 unfold bo
 by_cases hne:I.Nonempty
 ·simp only [hne,↓reduceIte]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc:P c=I
  ·have hbad:¬ (P c).Nonempty:=by
    intro hp
    exact hI (hc ▸ hP c hp)
   exact False.elim (hbad (hc ▸ hne))
  ·simp [hc]
 ·simp [hne]
omit [DecidableEq Color] in
theorem kN (P:Color->Finset E)
  (a:Color->ℝ):
  aA (bo P a)=
   ∑ c:Color,if (P c).Nonempty then a c else 0:=by
 classical
 unfold aA bo
 calc
  (∑ I:Finset E,if I.Nonempty then
    ∑ c:Color,if P c=I then a c else 0 else 0)=
    ∑ I:Finset E,∑ c:Color,
     if I.Nonempty/\P c=I then a c else 0:=by
   apply Finset.sum_congr rfl
   intro I _
   by_cases hI:I.Nonempty<;> simp [hI]
  _=∑ c:Color,∑ I:Finset E,
     if I.Nonempty/\P c=I then a c else 0:=Finset.sum_comm
  _=∑ c:Color,if (P c).Nonempty then a c else 0:=by
   apply Finset.sum_congr rfl
   intro c _
   calc
    (∑ I:Finset E,if I.Nonempty/\P c=I then a c else 0)=
      ∑ I:Finset E,
       if I=P c then (if I.Nonempty then a c else 0) else 0:=by
     apply Finset.sum_congr rfl
     intro I _
     by_cases hI:I=P c<;>
      by_cases hne:I.Nonempty<;> simp [hI,hne,eq_comm]
    _=_:=by simp
omit [DecidableEq Color] in
theorem jC (P:Color->Finset E)
  (a:Color->ℝ) (ha:∀ c,0<=a c):
  aA (bo P a)<=∑ c:Color,a c:=by
 rw [kN]
 apply Finset.sum_le_sum
 intro c _
 split_ifs
 ·exact le_refl _
 ·exact ha c
omit [DecidableEq Color] in
theorem jg (P:Color->Finset E)
  (a:Color->ℝ) (e:E):
  aP (bo P a) e=
   ∑ c:Color,if e∈P c then a c else 0:=by
 classical
 unfold aP bo
 calc
  (∑ I:Finset E,if e∈I then
    (if I.Nonempty then ∑ c:Color,if P c=I then a c else 0 else 0)
    else 0)=
    ∑ I:Finset E,∑ c:Color,
     if e∈I/\P c=I then a c else 0:=by
   apply Finset.sum_congr rfl
   intro I _
   by_cases he:e∈I
   ·have hI:I.Nonempty:=⟨e,he⟩
    simp [he,hI]
   ·simp [he]
  _=∑ c:Color,∑ I:Finset E,
     if e∈I/\P c=I then a c else 0:=Finset.sum_comm
  _=∑ c:Color,if e∈P c then a c else 0:=by
   apply Finset.sum_congr rfl
   intro c _
   calc
    (∑ I:Finset E,if e∈I/\P c=I then a c else 0)=
      ∑ I:Finset E,
       if I=P c then (if e∈I then a c else 0) else 0:=by
     apply Finset.sum_congr rfl
     intro I _
     by_cases hI:I=P c<;>
      by_cases he:e∈I<;> simp [hI,he,eq_comm]
    _=_:=by simp
omit [DecidableEq Color] in
theorem j0 (P:Color->Finset E)
  (a:Color->ℝ) (ha:∀ c,0<=a c)
  (d:E->ℝ) (hd:∀ e,0<=d e)
  (hselect:∀ e,0< d e->∃ c,e∈P c/\d e<=a c):
  ∀ e,d e<=aP (bo P a) e:=by
 intro e
 rw [jg]
 by_cases hde:d e=0
 ·rw [hde]
  exact Finset.sum_nonneg (by intro c _;split_ifs<;> simp [ha])
 obtain ⟨c,hec,hcap⟩:=hselect e (lt_of_le_of_ne (hd e) (Ne.symm hde))
 have hsingle:a c<=∑ c':Color,if e∈P c' then a c' else 0:=by
  have hs:=Finset.single_le_sum
   (s:=(Finset.univ:Finset Color))
   (f:=fun c'=> if e∈P c' then a c' else 0)
   (by intro c' _;split_ifs<;> simp [ha])
   (Finset.mem_univ c)
  simpa [hec] using hs
 exact hcap.trans hsingle
variable {V:Type*} [Fintype V] [DecidableEq V]
noncomputable def cF (G:SimpleGraph V)
  (C:G.EdgeLabeling Color) (c:Color):Finset (Sym2 V):=by
 classical
 exact Finset.univ.filter
  (fun e=> cg G.Adj G.symm e/\e∈me G C c)
omit [Fintype Color] [DecidableEq Color] [DecidableEq V] in
theorem dL (G:SimpleGraph V)
  (C:G.EdgeLabeling Color) (c:Color) (e:Sym2 V):
  e∈cF G C c↔
   cg G.Adj G.symm e/\e∈me G C c:=by
 classical
 simp [cF]
omit [Fintype Color] [DecidableEq Color] [DecidableEq V] in
theorem jD (G:SimpleGraph V)
  (C:G.EdgeLabeling Color)
  (hC:aR G C)
  (c:Color) (hne:(cF G C c).Nonempty):
  aM (J23 G.Adj G.symm) (cF G C c):=by
 refine ⟨hne,?_⟩
 intro e he f hf hne' hconf
 exact (kM G C hC c)
  ((dL G C c e).mp he).2
  ((dL G C c f).mp hf).2 hne' hconf
omit [Fintype Color] [DecidableEq Color] [DecidableEq V] in
theorem fg (G:SimpleGraph V)
  (C:G.EdgeLabeling Color) (e:Sym2 V)
  (he:cg G.Adj G.symm e):
  e∈cF G C (C ⟨e,he.1⟩):=by
 classical
 apply (dL G C _ e).mpr
 exact ⟨he,⟨he.1,rfl⟩⟩
omit [DecidableEq Color] in
theorem ji (G:SimpleGraph V)
  (C:G.EdgeLabeling Color)
  (hC:aR G C)
  (w:V->ℝ) (hw:∀ i,0<=w i)
  (a:Color->ℝ) (ha:∀ c,0<=a c)
  (hcapacity:∀ c e,e∈cF G C c->
   aS G.Adj G.symm w e<=a c):
  ∃ z:Finset (Sym2 V)->ℝ,
   (∀ I,0<=z I)/\
   (∀ I,¬ aM (J23 G.Adj G.symm) I->z I=0)/\
   (∀ e,aS G.Adj G.symm w e<=aP z e)/\
   aA z<=∑ c:Color,a c:=by
 let P:=cF G C
 let z:=bo P a
 refine ⟨z,?_,?_,?_,?_⟩
 ·exact jZ P a ha
 ·exact jB (J23 G.Adj G.symm)
   P a (fun c hc=> jD G C hC c hc)
 ·apply j0 P a ha
   (aS G.Adj G.symm w)
   (jI G.Adj G.symm w hw)
  intro e hpos
  have hactive:cg G.Adj G.symm e:=by
   by_contra h
   have:aS G.Adj G.symm w e=0:=by
    simp [aS,h]
   linarith
  let c:Color:=C ⟨e,hactive.1⟩
  exact ⟨c,fg G C e hactive,
   hcapacity c e (fg G C e hactive)⟩
 ·exact jC P a ha
end Erdos809
namespace Erdos809
variable {V Color:Type*} [Fintype V] [DecidableEq V]
noncomputable def bF (G:SimpleGraph V)
  (C:G.EdgeLabeling Color) (w:V->ℝ) (color:Color):ℝ:=by
 classical
 exact
  (insert 0
   (((Finset.univ:Finset G.edgeSet).filter (fun e=> C e=color)).image
    (fun e=> aS G.Adj G.symm w e.1))).max' (by simp)
theorem la (G:SimpleGraph V)
  (C:G.EdgeLabeling Color) (w:V->ℝ) (color:Color):
  0<=bF G C w color:=by
 classical
 unfold bF
 exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
theorem hX (G:SimpleGraph V)
  (C:G.EdgeLabeling Color) (w:V->ℝ) (color:Color)
  (e:G.edgeSet) (he:C e=color):
  aS G.Adj G.symm w e.1<=bF G C w color:=by
 classical
 have hfiltered:
   e∈(Finset.univ:Finset G.edgeSet).filter (fun f=> C f=color):=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
 have himage:
   aS G.Adj G.symm w e.1∈
    ((Finset.univ:Finset G.edgeSet).filter
     (fun f=> C f=color)).image
     (fun f=> aS G.Adj G.symm w f.1):=
  Finset.mem_image.mpr ⟨e,hfiltered,rfl⟩
 unfold bF
 exact Finset.le_max' _ _ (Finset.mem_insert_of_mem himage)
theorem fs (G:SimpleGraph V)
  (C:G.EdgeLabeling Color) (w:V->ℝ) (color:Color)
  {e:Sym2 V} (he:e∈me G C color):
  aS G.Adj G.symm w e<=bF G C w color:=by
 obtain ⟨heG,hcolor⟩:=he
 exact hX G C w color ⟨e,heG⟩ hcolor
theorem hh (G:SimpleGraph V)
  (C:G.EdgeLabeling Color) (w:V->ℝ) (color:Color)
  {B:ℝ} (hB:0<=B)
  (hpoint:∀ e:G.edgeSet,C e=color->
   aS G.Adj G.symm w e.1<=B):
  bF G C w color<=B:=by
 classical
 unfold bF
 apply Finset.max'_le
 intro x hx
 rcases Finset.mem_insert.mp hx with hx | hx
 ·subst x
  exact hB
 ·obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
  exact hpoint e (Finset.mem_filter.mp he).2
theorem iN (G:SimpleGraph V)
  (C:G.EdgeLabeling Color) (w:V->ℝ)
  {B:ℝ} (hB:0<=B)
  (hpoint:∀ e:G.edgeSet,
   aS G.Adj G.symm w e.1<=B)
  (color:Color):
  bF G C w color<=B:=
 hh G C w color hB (fun e _=> hpoint e)
end Erdos809
namespace Erdos809
variable {V:Type*}
def bl (G H:SimpleGraph V):Prop:=
 ∀ (v:Fin 7->V) (_hv:am H v) (i j:Fin 7),
  s(v i,v (i+1))≠s(v j,v (j+1))->
   ∃ (w:Fin 7->V) (_hw:am G w),
    Function.Injective w/\∃ a b:Fin 7,
     s(w a,w (a+1))=s(v i,v (i+1))/\
     s(w b,w (b+1))=s(v j,v (j+1))
theorem dp {n k:ℕ}
  {G H:SimpleGraph (Fin n)} (C:G.EdgeLabeling (Fin k))
  (hHG:H<=G) (hRainbow:ab 7 G C)
  (hLift:bl G H):
  aR H (C.pullback (SimpleGraph.Hom.ofLE hHG)):=by
 intro v hv i j hdistinct
 obtain ⟨w,hw,hinj,a,b,ha,hb⟩:=hLift v hv i j hdistinct
 have hab:a≠b:=by
  intro heq
  subst b
  exact hdistinct (ha.symm.trans hb)
 have hcolors:=hRainbow w hinj hw
 have hcolorA:
   (C.pullback (SimpleGraph.Hom.ofLE hHG)).get (v i) (v (i+1)) (hv i)=
    C.get (w a) (w (a+1)) (hw a):=by
  change C ⟨s(v i,v (i+1)),_⟩=C ⟨s(w a,w (a+1)),_⟩
  exact congrArg C (Subtype.ext ha.symm)
 have hcolorB:
   (C.pullback (SimpleGraph.Hom.ofLE hHG)).get (v j) (v (j+1)) (hv j)=
    C.get (w b) (w (b+1)) (hw b):=by
  change C ⟨s(v j,v (j+1)),_⟩=C ⟨s(w b,w (b+1)),_⟩
  exact congrArg C (Subtype.ext hb.symm)
 rw [hcolorA,hcolorB]
 exact fun heq=> hab (hcolors heq)
end Erdos809
namespace Erdos809
variable {n k:ℕ}
theorem gO
  (H:SimpleGraph (Fin n)) (w:Fin n->ℝ)
  (hw:∀ i,0<=w i) (M:ℝ) (hM:0<=M)
  (hupper:∀ i,w i<=M) (e:Sym2 (Fin n)):
  aS H.Adj H.symm w e<=M^2:=by
 classical
 have hpair (f:Sym2 (Fin n)):ki w f<=M^2:=by
  induction f using Sym2.ind with
  | _ a b=>
   have hprod:w a*w b<=M^2:=by
    calc
     w a*w b<=M*w b:=
      mul_le_mul_of_nonneg_right (hupper a) (hw b)
     _<=M*M:=mul_le_mul_of_nonneg_left (hupper b) hM
     _=M^2:=by ring
   by_cases hab:a=b
   ·subst b
    simp only [pairCapacity_mk,↓reduceIte]
    have hnonneg:0<=w a*w a:=mul_nonneg (hw a) (hw a)
    linarith
   ·simpa [pairCapacity_mk,hab] using hprod
 by_cases hactive:cg H.Adj H.symm e
 ·by_cases hsupport:gT H.Adj H.symm e
  ·simpa [aS,bk,hactive,hsupport] using hpair e
  ·simp [aS,bk,hactive,hsupport]
   exact sq_nonneg M
 ·simp [aS,hactive]
  exact sq_nonneg M
theorem e4
  (H:SimpleGraph (Fin n)) (C:H.EdgeLabeling (Fin k))
  (hC:aR H C)
  (w:Fin n->ℝ) (hw:∀ i,0<=w i):
  ∃ z:Finset (Sym2 (Fin n))->ℝ,
   (∀ I,0<=z I)/\
   (∀ I,¬ aM (J23 H.Adj H.symm) I->z I=0)/\
   (∀ e,aS H.Adj H.symm w e<=aP z e)/\
   aA z<=∑ c:Fin k,bF H C w c:=by
 exact ji H C hC w hw
  (bF H C w)
  (la H C w)
  (fun c e he=> fs H C w c
   ((dL H C c e).mp he).2)
theorem f6
  (H:SimpleGraph (Fin n)) (C:H.EdgeLabeling (Fin k))
  (hC:aR H C)
  (w:Fin n->ℝ) (hw:∀ i,0<=w i)
  (hwt:av w=1)
  (hQ:(1/4:ℝ)< ah H.Adj w):
  (1/8:ℝ)< ∑ c:Fin k,bF H C w c:=by
 obtain ⟨z,hz,hsupp,hcover,hcost⟩:=
  e4 H C hC w hw
 exact (jh H.Adj H.symm w hw hwt
  z hz hsupp hcover hQ).trans_le hcost
theorem jO
  (H:SimpleGraph (Fin n)) (C:H.EdgeLabeling (Fin k))
  (hC:aR H C)
  (w:Fin n->ℝ) (hw:∀ i,0<=w i)
  (hwt:av w=1)
  (hQ:(1/4:ℝ)< ah H.Adj w)
  (B:ℝ) (hB:0<=B)
  (hpoint:∀ e:H.edgeSet,
   aS H.Adj H.symm w e.1<=B):
  (1/8:ℝ)< (k:ℝ)*B:=by
 have hstrict:=f6 H C hC w hw hwt hQ
 have hsum:(∑ c:Fin k,bF H C w c)<=
   ∑ _c:Fin k,B:=by
  apply Finset.sum_le_sum
  intro c _
  exact iN H C w hB hpoint c
 simpa using hstrict.trans_le hsum
theorem f8
  (G H:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin k))
  (hHG:H<=G) (hRainbow:ab 7 G C)
  (hLift:bl G H)
  (w:Fin n->ℝ) (hw:∀ i,0<=w i)
  (hwt:av w=1)
  (hQ:(1/4:ℝ)< ah H.Adj w)
  (B:ℝ) (hB:0<=B)
  (hpoint:∀ e:H.edgeSet,
   aS H.Adj H.symm w e.1<=B):
  (1/8:ℝ)< (k:ℝ)*B:=by
 let D:=C.pullback (SimpleGraph.Hom.ofLE hHG)
 have hD:aR H D:=
  dp C hHG hRainbow hLift
 exact jO H D hD w hw hwt hQ B hB hpoint
theorem fa
  (G H:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin k))
  (hHG:H<=G) (hRainbow:ab 7 G C)
  (hLift:bl G H)
  (w:Fin n->ℝ) (hw:∀ i,0<=w i)
  (hwt:av w=1)
  (hQ:(1/4:ℝ)< ah H.Adj w)
  (M:ℝ) (hM:0<=M) (hupper:∀ i,w i<=M):
  (1/8:ℝ)< (k:ℝ)*M^2:=by
 have hbound:=f8 G H C hHG hRainbow
  hLift w hw hwt hQ (M^2) (sq_nonneg M)
  (fun e=> gO H w hw M hM hupper e.1)
 nlinarith
end Erdos809
namespace Erdos809
variable {n:ℕ}
noncomputable def al (H:SimpleGraph (Fin n)):Fin n->Fin n->ℝ:=
 a9 H.Adj
theorem mC (H:SimpleGraph (Fin n)):
  ∀ i j,al H i j=al H j i:=
 gV H.Adj H.symm
theorem fy (H:SimpleGraph (Fin n)) (i j:Fin n):
  0<=al H i j:=by
 classical
 by_cases h:H.Adj i j<;> simp [al,a9,h]
theorem fz (H:SimpleGraph (Fin n)) (i j:Fin n):
  al H i j<=1:=by
 classical
 by_cases h:H.Adj i j<;> simp [al,a9,h]
theorem iC (H:SimpleGraph (Fin n))
  (w:Fin n->ℝ):
  aF (al H) w=ah H.Adj w:=
 c0 H.Adj w
noncomputable def ae (n:ℕ) (_i:Fin n):ℝ:=
 1/(n:ℝ)
theorem ck (hn:0< n) (i:Fin n):
  0< ae n i:=by
 simp [ae,Nat.cast_pos.mpr hn]
theorem e8 (hn:0< n):
  (∑ i:Fin n,ae n i)=1:=by
 simp [ae,Nat.cast_ne_zero.mpr hn.ne']
theorem bf (H:SimpleGraph (Fin n))
  (hn:0< n):
  ah H.Adj (ae n)=
   (Nat.card H.edgeSet:ℝ)/(n:ℝ)^2:=by
 classical
 have hdegree (i:Fin n):
   ao H.Adj (ae n) i=
    (H.degree i:ℝ)/(n:ℝ):=by
  simp only [ao,ae]
  rw [←Finset.sum_filter]
  rw [←H.neighborFinset_eq_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,
   H.card_neighborFinset_eq_degree]
  ring
 have hhandshake:
   (∑ i:Fin n,(H.degree i:ℝ))=2*(Nat.card H.edgeSet:ℝ):=by
  have h:=H.sum_degrees_eq_twice_card_edges
  rw [←H.card_edgeSet] at h
  have hnat:(∑ i:Fin n,H.degree i)=2*Nat.card H.edgeSet:=by
   simpa only [Nat.card_eq_fintype_card] using h
  exact_mod_cast hnat
 unfold ah
 simp_rw [hdegree,ae]
 have hnreal:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr hn.ne'
 calc
  (1/2:ℝ)*∑ i:Fin n,1/(n:ℝ)*((H.degree i:ℝ)/(n:ℝ))=
    (1/2:ℝ)*((∑ i:Fin n,(H.degree i:ℝ))/(n:ℝ)^2):=by
   congr 1
   rw [Finset.sum_div]
   apply Finset.sum_congr rfl
   intro i _
   field_simp
  _=(Nat.card H.edgeSet:ℝ)/(n:ℝ)^2:=by
   rw [hhandshake]
   ring
theorem jT (H:SimpleGraph (Fin n))
  (hn:0< n) (i:Fin n):
  degree (al H) (ae n) i<=1:=by
 calc
  degree (al H) (ae n) i<=
    ∑ j:Fin n,ae n j:=by
   unfold degree
   apply Finset.sum_le_sum
   intro j _
   exact mul_le_of_le_one_left (le_of_lt (ck hn j))
    (fz H i j)
  _=1:=e8 hn
theorem kG (H:SimpleGraph (Fin n))
  (hn:0< n):
  0<=bi (al H) (ae n):=by
 unfold bi degree
 apply Finset.sum_nonneg
 intro i _
 apply mul_nonneg (le_of_lt (ck hn i))
 apply Finset.sum_nonneg
 intro j _
 exact mul_nonneg (fy H i j)
  (le_of_lt (ck hn j))
theorem kF (H:SimpleGraph (Fin n))
  (hn:0< n) (γ:ℝ) (hγ:0<=γ) (i:Fin n):
  bd (al H) (ae n) γ i<=
   (1+γ)/(n:ℝ):=by
 have hd:=jT H hn i
 have hm:=kG H hn
 have hdegree:=mul_le_mul_of_nonneg_left hd hγ
 have hmean:=mul_nonneg hγ hm
 have hfactor:
   1+γ*(degree (al H) (ae n) i-
    bi (al H) (ae n))<=1+γ:=by
  nlinarith
 calc
  bd (al H) (ae n) γ i<=
    ae n i*(1+γ):=by
   unfold bd
   exact mul_le_mul_of_nonneg_left hfactor
    (le_of_lt (ck hn i))
  _=(1+γ)/(n:ℝ):=by
   simp only [ae]
   ring
theorem kc (H:SimpleGraph (Fin n))
  (hn:0< n) (γ:ℝ) (hγ₀:0<=γ) (hγ₁:γ< 1):
  (∑ i:Fin n,
   bd (al H) (ae n) γ i=1)/\
   (∀ i,0< bd (al H) (ae n) γ i)/\
   ah H.Adj
     (bd (al H) (ae n) γ)>=
    ah H.Adj (ae n)+
     (γ-γ^2/2)*
      ax (al H) (ae n):=by
 simpa only [iC] using
  mh (al H) (ae n) γ
   (mC H) (fy H)
   (fz H) (ck hn)
   (e8 hn) hγ₀ hγ₁
end Erdos809
namespace Erdos809
theorem bM
  {n k:ℕ} (hn:0< n)
  (G H:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin k))
  (hHG:H<=G) (hRainbow:ab 7 G C)
  (hLift:bl G H)
  (γ η v:ℝ) (hγpos:0< γ) (hγlt:γ< 1)
  (hGbase:(1/4:ℝ)<=
   ah G.Adj (ae n))
  (hdelete:ah G.Adj (ae n)-
   ah H.Adj (ae n)<=η)
  (hvariance:v<=ax (al H) (ae n))
  (hgain:η< (γ-γ^2/2)*v):
  (1/8:ℝ)< (k:ℝ)*((1+γ)/(n:ℝ))^2:=by
 let w:=bd (al H) (ae n) γ
 have hprops:=kc H hn γ (le_of_lt hγpos) hγlt
 have hcoeff:0<=γ-γ^2/2:=by nlinarith
 have hVgain:=mul_le_mul_of_nonneg_left hvariance hcoeff
 have hQ:(1/4:ℝ)< ah H.Adj w:=by
  dsimp [w]
  linarith [hprops.2.2,hVgain]
 have hM:0<=(1+γ)/(n:ℝ):=by
  apply div_nonneg
  ·linarith
  ·exact_mod_cast hn.le
 exact fa G H C hHG hRainbow
  hLift w (fun i=> le_of_lt (hprops.2.1 i)) hprops.1 hQ
  ((1+γ)/(n:ℝ)) hM
  (kF H hn γ (le_of_lt hγpos))
end Erdos809
namespace Erdos809
theorem ch (ε:ℝ) (hε:0< ε):
  ∃ γ:ℝ,0< γ/\γ< 1/\0< γ-γ^2/2/\
   (1/8-ε)*(1+γ)^2< (1/8:ℝ):=by
 let γ:ℝ:=min ε (1/2)
 have hγpos:0< γ:=lt_min hε (by norm_num)
 have hγeps:γ<=ε:=min_le_left _ _
 have hγhalf:γ<=1/2:=min_le_right _ _
 have hγone:γ< 1:=by linarith
 have hγsq:γ^2< γ:=by
  have h:=mul_lt_mul_of_pos_left hγone hγpos
  nlinarith
 have hγmargin:0< γ-γ^2/2:=by linarith
 refine ⟨γ,hγpos,hγone,hγmargin,?_⟩
 by_cases hp:0<=(1/8:ℝ)-ε
 ·have hsquare:(1+γ)^2<=1+3*γ:=by nlinarith
  have hfirst:=mul_le_mul_of_nonneg_left hsquare hp
  have hsecond:(1/8-ε)*(1+3*γ)<=
    (1/8-ε)*(1+3*ε):=by
   apply mul_le_mul_of_nonneg_left
   ·linarith
   ·exact hp
  have hlast:(1/8-ε)*(1+3*ε)< (1/8:ℝ):=by
   nlinarith [sq_nonneg ε]
  exact lt_of_le_of_lt (le_trans hfirst hsecond) hlast
 ·have hpneg:(1/8:ℝ)-ε< 0:=lt_of_not_ge hp
  have hsquare:0<=(1+γ)^2:=sq_nonneg _
  have hprod:(1/8-ε)*(1+γ)^2<=0:=
   mul_nonpos_of_nonpos_of_nonneg hpneg.le hsquare
  linarith
theorem cj
  (n k:ℕ) (ε γ:ℝ) (hn:0< n)
  (hmargin:(1/8-ε)*(1+γ)^2< (1/8:ℝ))
  (hbound:(1/8:ℝ)< (k:ℝ)*((1+γ)/(n:ℝ))^2):
  1/8-ε< (k:ℝ)/(n:ℝ)^2:=by
 have hnreal:(n:ℝ)≠0:=by
  exact_mod_cast (Nat.ne_of_gt hn)
 have hrewrite:(k:ℝ)*((1+γ)/(n:ℝ))^2=
   ((k:ℝ)/(n:ℝ)^2)*(1+γ)^2:=by
  ring
 rw [hrewrite] at hbound
 have hfactor:0< (1+γ)^2:=by
  by_contra hnot
  have hzero:(1+γ)^2=0:=
   le_antisymm (le_of_not_gt hnot) (sq_nonneg _)
  rw [hzero,mul_zero] at hbound
  norm_num at hbound
 exact (mul_lt_mul_iff_of_pos_right hfactor).mp (lt_trans hmargin hbound)
end Erdos809
namespace Erdos809
theorem bq
  {n:ℕ} (hn:0< n) (G:SimpleGraph (Fin n))
  (hcard:Nat.card G.edgeSet=n*n/4+1):
  (1/4:ℝ)< ah G.Adj (ae n):=by
 have hmod:n*n % 4< 4:=Nat.mod_lt _ (by norm_num)
 have hdiv:n*n % 4+4*(n*n/4)=n*n:=by
  simpa [Nat.mul_comm] using Nat.mod_add_div (n*n) 4
 have hnat:n*n< 4*Nat.card G.edgeSet:=by
  rw [hcard]
  omega
 have hreal:(n:ℝ)*(n:ℝ)<
   4*(Nat.card G.edgeSet:ℝ):=by
  exact_mod_cast hnat
 have hnreal:0< (n:ℝ):=Nat.cast_pos.mpr hn
 rw [bf G hn]
 apply (lt_div_iff₀ (pow_pos hnreal 2)).2
 nlinarith
theorem bI
  {n:ℕ} (hn:0< n) (G H:SimpleGraph (Fin n))
  (loss:ℝ)
  (hcount:(Nat.card G.edgeSet:ℝ)-
   (Nat.card H.edgeSet:ℝ)<=loss*(n:ℝ)^2):
  ah G.Adj (ae n)-
   ah H.Adj (ae n)<=loss:=by
 rw [bf G hn,
  bf H hn]
 have hnreal:0< (n:ℝ):=Nat.cast_pos.mpr hn
 have hnpow:0< (n:ℝ)^2:=pow_pos hnreal _
 have hrewrite:
   (Nat.card G.edgeSet:ℝ)/(n:ℝ)^2-
    (Nat.card H.edgeSet:ℝ)/(n:ℝ)^2=
     ((Nat.card G.edgeSet:ℝ)-
      (Nat.card H.edgeSet:ℝ))/(n:ℝ)^2:=by ring
 rw [hrewrite]
 exact (div_le_iff₀ hnpow).2 hcount
end Erdos809
namespace Erdos809
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem ee
  (P:Finpartition (univ:Finset V)) (L:ℕ)
  (hL:0< L) (hPL:P.parts.card<=L)
  (hn:2*L<=Fintype.card V):
  0< Fintype.card V/P.parts.card:=by
 have hn0:0< Fintype.card V:=by omega
 have hUniv:(univ:Finset V)≠∅:=
  (Finset.card_pos.mp (by simpa using hn0)).ne_empty
 have hp:0< P.parts.card:=
  (P.parts_nonempty (by simpa using hUniv)).card_pos
 have hpn:P.parts.card<=Fintype.card V:=by omega
 exact Nat.div_pos hpn hp
theorem c2
  (P:Finpartition (univ:Finset V)) (L:ℕ)
  (hP:P.IsEquipartition) (hL:0< L)
  (hPL:P.parts.card<=L) (hn:2*L<=Fintype.card V)
  (U:Finset V) (hU:U∈P.parts):
  Fintype.card V/P.parts.card<=U.card/\
   U.card<=2*(Fintype.card V/P.parts.card):=by
 have hM:=ee P L hL hPL hn
 constructor
 ·simpa using hP.average_le_card_part hU
 ·have hupper:=hP.card_part_le_average_add_one hU
  simp only [card_univ] at hupper
  omega
theorem eV
  (P:Finpartition (univ:Finset V)) (L:ℕ)
  (hP:P.IsEquipartition) (hL:0< L)
  (hPL:P.parts.card<=L) (hn:2*L<=Fintype.card V):
  Fintype.card V<=2*L*(Fintype.card V/P.parts.card):=by
 let M:=Fintype.card V/P.parts.card
 have hsum:Fintype.card V<=P.parts.card*(2*M):=by
  calc
   Fintype.card V=∑ U∈P.parts,U.card:=by
    simpa using P.sum_card_parts.symm
   _<=P.parts.card*(2*M):=by
    simpa using Finset.sum_le_card_nsmul P.parts Finset.card (2*M)
     (fun U hU=> (c2 P L hP hL hPL hn U hU).2)
 have hmul:P.parts.card*(2*M)<=2*L*M:=by
  calc
   _=2*P.parts.card*M:=by
    simp [mul_comm,mul_left_comm]
   _<=2*L*M:=Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 hPL)
 exact hsum.trans hmul
theorem k6
  (P:Finpartition (univ:Finset V)) (L Q:ℕ)
  (hL:0< L) (hQ:0< Q) (hPL:P.parts.card<=L)
  (hn:Q*L<=Fintype.card V):
  Q<=Fintype.card V/P.parts.card:=by
 have hn0:0< Fintype.card V:=by
  have:0< Q*L:=Nat.mul_pos hQ hL
  omega
 have hUniv:(univ:Finset V)≠∅:=
  (Finset.card_pos.mp (by simpa using hn0)).ne_empty
 have hp:0< P.parts.card:=
  (P.parts_nonempty (by simpa using hUniv)).card_pos
 apply (Nat.le_div_iff_mul_le hp).2
 exact (Nat.mul_le_mul_left Q hPL).trans hn
theorem gA
  (n L M r K:ℕ) (c:ℝ)
  (hM:0< M) (hn:n<=2*L*M)
  (hmargin:(K:ℝ)*(2*(L:ℝ))^r< c*M):
  (K:ℝ)*(n:ℝ)^r< c*(M:ℝ)^(r+1):=by
 have hnreal:(n:ℝ)<=(2*(L:ℝ))*(M:ℝ):=by
  exact_mod_cast hn
 have hMreal:(0:ℝ)< M:=by exact_mod_cast hM
 calc
  (K:ℝ)*(n:ℝ)^r<=
    (K:ℝ)*((2*(L:ℝ))*M)^r:=by gcongr
  _=((K:ℝ)*(2*(L:ℝ))^r)*(M:ℝ)^r:=by
   rw [mul_pow]
   ring
  _< (c*M)*(M:ℝ)^r:=
   mul_lt_mul_of_pos_right hmargin (pow_pos hMreal _)
  _=c*(M:ℝ)^(r+1):=by
   rw [pow_succ]
   ring
theorem b0
  (P:Finpartition (univ:Finset V)) (L Q r K:ℕ) (c:ℝ)
  (hP:P.IsEquipartition) (hL:0< L) (hQ:2<=Q)
  (hPL:P.parts.card<=L) (hn:Q*L<=Fintype.card V)
  (hc:0< c)
  (hmargin:(K:ℝ)*(2*(L:ℝ))^r< c*Q):
  (K:ℝ)*(Fintype.card V:ℝ)^r<
   c*((Fintype.card V/P.parts.card:ℕ):ℝ)^(r+1):=by
 have hnlarge:2*L<=Fintype.card V:=
  (Nat.mul_le_mul_right L hQ).trans hn
 have hM:=ee P L hL hPL hnlarge
 have hMQ:=k6 P L Q hL (by omega) hPL hn
 have hMreal:(Q:ℝ)<=((Fintype.card V/P.parts.card:ℕ):ℝ):=by
  exact_mod_cast hMQ
 have hmarginM:(K:ℝ)*(2*(L:ℝ))^r<
   c*((Fintype.card V/P.parts.card:ℕ):ℝ):=
  hmargin.trans_le (mul_le_mul_of_nonneg_left hMreal hc.le)
 exact gA
  (Fintype.card V) L (Fintype.card V/P.parts.card) r K c hM
  (eV P L hP hL hPL hnlarge) hmarginM
end Erdos809
namespace Erdos809
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem lO (r:ℕ) (i j:Fin r) (hij:i≠j):
  (univ.filter (fun f:Fin r->V=> f i=f j)).card<=
   Fintype.card V^(r-1):=by
 classical
 let E:={f:Fin r->V//f i=f j}
 let R:={k:Fin r//k≠j}
 let restrict:E->R->V:=fun f k=> f.1 k.1
 have hinj:Function.Injective restrict:=by
  intro f g h
  apply Subtype.ext
  funext k
  by_cases hkj:k=j
  ·subst k
   have hi:f.1 i=g.1 i:=congrFun h ⟨i,hij⟩
   exact f.2.symm.trans (hi.trans g.2)
  ·exact congrFun h ⟨k,hkj⟩
 have hcard:Fintype.card E<=Fintype.card (R->V):=
  Fintype.card_le_of_injective restrict hinj
 have hR:Fintype.card R=r-1:=by
  simp only [R,Fintype.card_subtype]
  rw [Finset.filter_ne']
  simp
 simpa [E,Fintype.card_subtype,Fintype.card_fun,hR] using hcard
theorem lN (r:ℕ) (F:Finset V) (i:Fin r):
  (univ.filter (fun f:Fin r->V=> f i∈F)).card<=
   F.card*Fintype.card V^(r-1):=by
 classical
 let E:={f:Fin r->V//f i∈F}
 let R:={k:Fin r//k≠i}
 let restrict:E->F × (R->V):=
  fun f=> (⟨f.1 i,f.2⟩,fun k=> f.1 k.1)
 have hinj:Function.Injective restrict:=by
  intro f g h
  apply Subtype.ext
  funext k
  by_cases hki:k=i
  ·subst k
   exact congrArg Subtype.val (congrArg Prod.fst h)
  ·exact congrFun (congrArg Prod.snd h) ⟨k,hki⟩
 have hcard:Fintype.card E<=Fintype.card (F × (R->V)):=
  Fintype.card_le_of_injective restrict hinj
 have hR:Fintype.card R=r-1:=by
  simp only [R,Fintype.card_subtype]
  rw [Finset.filter_ne']
  simp
 simpa [E,Fintype.card_subtype,Fintype.card_prod,Fintype.card_coe,
  Fintype.card_fun,hR] using hcard
def dl (r:ℕ):Finset (Fin r->V):=
 univ.filter (fun f=> ¬Function.Injective f)
def dk (r:ℕ) (F:Finset V):Finset (Fin r->V):=
 univ.filter (fun f=> ∃ i:Fin r,f i∈F)
theorem jA (r:ℕ):
  (dl (V:=V) r).card<=
   r*r*Fintype.card V^(r-1):=by
 classical
 let D:Finset (Fin r × Fin r):=Finset.univ.offDiag
 let T:Fin r × Fin r->Finset (Fin r->V):=
  fun p=> univ.filter (fun f=> f p.1=f p.2)
 have hsubset:dl (V:=V) r⊆D.biUnion T:=by
  intro f hf
  obtain ⟨i,j,hij,hne⟩:=Function.not_injective_iff.mp
   ((Finset.mem_filter.mp hf).2)
  exact Finset.mem_biUnion.mpr
   ⟨(i,j),Finset.mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hne⟩,
    Finset.mem_filter.mpr ⟨mem_univ _,hij⟩⟩
 have hD:D.card<=r*r:=by
  simp only [D,Finset.offDiag_card,card_univ,Fintype.card_fin]
  exact Nat.sub_le _ _
 calc
  (dl (V:=V) r).card<=(D.biUnion T).card:=
   Finset.card_le_card hsubset
  _<=D.card*Fintype.card V^(r-1):=by
   apply Finset.card_biUnion_le_card_mul
   intro p hp
   exact lO r p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
  _<=r*r*Fintype.card V^(r-1):=by
   exact Nat.mul_le_mul_right _ hD
theorem jz (r:ℕ) (F:Finset V):
  (dk r F).card<=
   r*F.card*Fintype.card V^(r-1):=by
 classical
 let T:Fin r->Finset (Fin r->V):=
  fun i=> univ.filter (fun f=> f i∈F)
 have hsubset:dk r F⊆Finset.univ.biUnion T:=by
  intro f hf
  obtain ⟨i,hi⟩:=(Finset.mem_filter.mp hf).2
  exact Finset.mem_biUnion.mpr
   ⟨i,mem_univ _,Finset.mem_filter.mpr ⟨mem_univ _,hi⟩⟩
 calc
  (dk r F).card<=(Finset.univ.biUnion T).card:=
   Finset.card_le_card hsubset
  _<=r*(F.card*Fintype.card V^(r-1)):=by
   simpa using Finset.card_biUnion_le_card_mul Finset.univ T
    (F.card*Fintype.card V^(r-1))
    (fun i _=> lN r F i)
  _=r*F.card*Fintype.card V^(r-1):=by ring
theorem cz (r:ℕ)
  (F:Finset V) (W:Finset (Fin r->V))
  (hW:(r*r+r*F.card)*Fintype.card V^(r-1)< W.card):
  ∃ f∈W,Function.Injective f/\∀ i:Fin r,f i∉F:=by
 classical
 let B:=dl (V:=V) r∪dk r F
 have hB:B.card<=(r*r+r*F.card)*Fintype.card V^(r-1):=by
  calc
   B.card<=(dl (V:=V) r).card+
     (dk r F).card:=Finset.card_union_le _ _
   _<=r*r*Fintype.card V^(r-1)+
     r*F.card*Fintype.card V^(r-1):=
      Nat.add_le_add (jA r)
       (jz r F)
   _=(r*r+r*F.card)*Fintype.card V^(r-1):=by ring
 have hnsub:¬ W⊆B:=by
  intro hsub
  exact (Nat.not_lt_of_ge ((Finset.card_le_card hsub).trans hB)) hW
 obtain ⟨f,hfW,hfB⟩:=Finset.not_subset.mp hnsub
 refine ⟨f,hfW,?_,?_⟩
 ·by_contra hf
  exact hfB (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨mem_univ _,hf⟩)))
 ·intro i hi
  exact hfB (Finset.mem_union.mpr
   (Or.inr (Finset.mem_filter.mpr ⟨mem_univ _,⟨i,hi⟩⟩)))
def az (G:SimpleGraph V) (x y:V) (r:ℕ)
  (f:Fin (r+1)->V):Prop:=
 x≠y/\Function.Injective f/\
  (∀ i,f i≠x/\f i≠y)/\
  G.Adj x (f 0)/\
  (∀ i:Fin r,G.Adj (f i.castSucc) (f i.succ))/\
  G.Adj (f (Fin.last r)) y
noncomputable def bg (G:SimpleGraph V) (x y:V) (r:ℕ):
  Finset (Fin (r+1)->V):=by
 classical
 exact univ.filter (fun f=>
  G.Adj x (f 0)/\
  (∀ i:Fin r,G.Adj (f i.castSucc) (f i.succ))/\
  G.Adj (f (Fin.last r)) y)
theorem bA (G:SimpleGraph V)
  (F:Finset V) (x y:V) (r:ℕ)
  (W:Finset (Fin (r+1)->V)) (hW:W⊆bg G x y r)
  (hxy:x≠y)
  (hcount:
   ((r+1)*(r+1)+(r+1)*(insert x (insert y F)).card)*
    Fintype.card V^r< W.card):
  ∃ f∈W,az G x y r f/\∀ i,f i∉F:=by
 classical
 obtain ⟨f,hf,hinj,havoid⟩:=
  cz (r+1)
   (insert x (insert y F)) W (by simpa using hcount)
 have hpath:=(Finset.mem_filter.mp (hW hf)).2
 refine ⟨f,hf,⟨hxy,hinj,?_,hpath.1,hpath.2.1,hpath.2.2⟩,?_⟩
 ·intro i
  have hi:=havoid i
  simp only [Finset.mem_insert] at hi
  exact ⟨fun hx=> hi (Or.inl hx),fun hy=> hi (Or.inr (Or.inl hy))⟩
 ·intro i hi
  exact havoid i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))
noncomputable def aD (G:SimpleGraph V) [DecidableRel G.Adj]
  (ε:ℝ) (U T:Finset V):Finset V:=by
 classical
 exact U.filter (fun x=>
  ((T.filter (G.Adj x)).card:ℝ)<
   ((G.edgeDensity U T:ℝ)-ε)*T.card)
omit [Fintype V] in
theorem gq (G:SimpleGraph V)
  [DecidableRel G.Adj] (ε:ℝ) (U T:Finset V):
  ((G.interedges (aD G ε U T) T).card:ℝ)<=
   (aD G ε U T).card*T.card*
    ((G.edgeDensity U T:ℝ)-ε):=by
 classical
 refine (Nat.cast_le.2<|
  (Finset.card_le_card<| subset_of_eq (Rel.interedges_eq_biUnion _)).trans
   Finset.card_biUnion_le).trans ?_
 simp_rw [Nat.cast_sum,card_map,←nsmul_eq_mul,smul_mul_assoc,
  mul_comm (#T:ℝ)]
 exact Finset.sum_le_card_nsmul _ _ _ fun x hx=>
  (Finset.mem_filter.mp hx).2.le
omit [Fintype V] in
theorem im (G:SimpleGraph V)
  [DecidableRel G.Adj] {ε:ℝ} {U T:Finset V}
  (hε:0<=ε) (hdensity:2*ε<=(G.edgeDensity U T:ℝ)):
  (G.edgeDensity (aD G ε U T) T:ℝ)<=
   (G.edgeDensity U T:ℝ)-ε:=by
 rw [SimpleGraph.edgeDensity_def]
 push_cast
 refine div_le_of_le_mul₀ (by positivity) (sub_nonneg_of_le<| by linarith) ?_
 rw [mul_comm]
 exact gq G ε U T
omit [Fintype V] in
theorem gi (G:SimpleGraph V) [DecidableRel G.Adj]
  {ε:ℝ} {U T:Finset V}
  (hdensity:2*ε<=(G.edgeDensity U T:ℝ))
  (huniform:G.IsUniform ε U T):
  ((aD G ε U T).card:ℝ)<=U.card*ε:=by
 have hε:ε<=1:=
  (le_mul_of_one_le_left huniform.pos.le (by simp)).trans
   (hdensity.trans (by exact_mod_cast G.edgeDensity_le_one U T))
 by_contra! h
 have hreg:
   |(G.edgeDensity (aD G ε U T) T:ℝ)-
    G.edgeDensity U T|< ε:=
  huniform (Finset.filter_subset _ _) Subset.rfl h.le
   (mul_le_of_le_one_right (Nat.cast_nonneg _) hε)
 rw [abs_sub_lt_iff] at hreg
 linarith [im G huniform.pos.le hdensity]
omit [Fintype V] in
theorem cp (G:SimpleGraph V)
  [DecidableRel G.Adj] {ε:ℝ} {U T:Finset V}
  (hdensity:2*ε<=(G.edgeDensity U T:ℝ))
  (huniform:G.IsUniform ε U T):
  ((G.interedges (aD G ε U T) T).card:ℝ)<=
   ε*(U.card:ℝ)*T.card:=by
 calc
  ((G.interedges (aD G ε U T) T).card:ℝ)<=
    (aD G ε U T).card*T.card:=by
     exact_mod_cast G.card_interedges_le_mul _ _
  _<=((U.card:ℝ)*ε)*T.card:=by
   exact mul_le_mul_of_nonneg_right
    (gi G hdensity huniform) (Nat.cast_nonneg _)
  _=ε*(U.card:ℝ)*T.card:=by ring
omit [Fintype V] [DecidableEq V] in
theorem eU (G:SimpleGraph V) [DecidableRel G.Adj]
  {ε:ℝ} {U T:Finset V} {x:V}
  (hxU:x∈U) (hx:x∉aD G ε U T):
  ((G.edgeDensity U T:ℝ)-ε)*T.card<=
   ((T.filter (G.Adj x)).card:ℝ):=by
 classical
 exact le_of_not_gt (fun h=> hx (Finset.mem_filter.mpr ⟨hxU,h⟩))
end Erdos809
namespace Erdos809
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
 (G:SimpleGraph V) [DecidableRel G.Adj]
theorem iP
  (P:Finpartition (univ:Finset V)) (ε d:ℝ):
  ((univ ×ˢ univ).filter
   (fun (x,y)=> G.Adj x y/\¬(G.regularityReduced P ε d).Adj x y))⊆
   (P.nonUniforms G ε).biUnion (fun (U,T)=> U ×ˢ T)∪
    P.parts.biUnion offDiag∪
    (P.sparsePairs G d).biUnion (fun (U,T)=> G.interedges U T):=by
 rintro ⟨x,y⟩
 simp only [Finset.mem_filter,SimpleGraph.regularityReduced_adj,not_and,
  not_exists,not_le,Finset.mem_biUnion,Finset.mem_union,
  Finset.mem_product,Prod.exists,Finset.mem_offDiag,and_imp,
  or_assoc,and_assoc,P.mk_mem_nonUniforms,P.mk_mem_sparsePairs,
  G.mem_interedges_iff]
 intro hx hy hxy hnot
 replace hnot:=hnot hxy
 obtain ⟨U,hU,hxU⟩:=P.exists_mem hx
 obtain ⟨T,hT,hyT⟩:=P.exists_mem hy
 obtain rfl | hUT:=eq_or_ne U T
 ·exact Or.inr (Or.inl ⟨U,hU,hxU,hyT,G.ne_of_adj hxy⟩)
 by_cases hreg:G.IsUniform ε U T
 ·exact Or.inr (Or.inr
   ⟨U,T,hU,hT,hUT,hnot _ hU _ hT hxU hyT hUT hreg,hxU,hyT,hxy⟩)
 ·exact Or.inl ⟨U,T,hU,hT,hUT,hreg,hxU,hyT⟩
theorem g3
  (P:Finpartition (univ:Finset V)) (ε d τ:ℝ)
  (hV:Nonempty V) (hε:0< ε) (hd:0<=d) (hτ:0< τ)
  (hP:P.IsEquipartition) (hPε:P.IsUniform G ε)
  (hparts:4/τ<=(P.parts.card:ℝ)):
  (((univ ×ˢ univ).filter
   (fun (x,y)=> G.Adj x y/\
    ¬(G.regularityReduced P ε d).Adj x y)).card:ℝ)<
   (4*ε+τ/2+4*d)*(Fintype.card V:ℝ)^2:=by
 let A:=(P.nonUniforms G ε).biUnion (fun (U,T)=> U ×ˢ T)
 let B:=P.parts.biUnion offDiag
 let C:=(P.sparsePairs G d).biUnion (fun (U,T)=> G.interedges U T)
 have hA:(A.card:ℝ)< 4*ε*(Fintype.card V:ℝ)^2:=by
  simpa [A] using hP.sum_nonUniforms_lt (A:=univ) (G:=G)
   (Finset.univ_nonempty) hε hPε
 have hB:(B.card:ℝ)<=τ/2*(Fintype.card V:ℝ)^2:=by
  simpa [B] using hP.card_biUnion_offDiag_le hτ hparts
 have hC:(C.card:ℝ)<=4*d*(Fintype.card V:ℝ)^2:=by
  simpa [C] using hP.card_interedges_sparsePairs_le (G:=G) hd
 have hsubset:
   (univ ×ˢ univ).filter
    (fun (x,y)=> G.Adj x y/\
     ¬(G.regularityReduced P ε d).Adj x y)⊆A∪B∪C:=
  iP G P ε d
 have hcard:
   (((univ ×ˢ univ).filter
    (fun (x,y)=> G.Adj x y/\
     ¬(G.regularityReduced P ε d).Adj x y)).card:ℝ)<=
   A.card+B.card+C.card:=by
  have h₁:=Finset.card_le_card hsubset
  have h₂:=Finset.card_union_le (A∪B) C
  have h₃:=Finset.card_union_le A B
  exact_mod_cast le_trans h₁ (le_trans h₂ (by omega))
 nlinarith [hcard,hA,hB,hC]
theorem gh
  (P:Finpartition (univ:Finset V)) (ε d τ:ℝ)
  (hV:Nonempty V) (hε:0< ε) (hd:0<=d) (hτ:0< τ)
  (hP:P.IsEquipartition) (hPε:P.IsUniform G ε)
  (hparts:4/τ<=(P.parts.card:ℝ)):
  2*((G.edgeFinset.card:ℝ)-
   (G.regularityReduced P ε d).edgeFinset.card)<
   (4*ε+τ/2+4*d)*(Fintype.card V:ℝ)^2:=by
 have hordered:=g3 G P ε d τ
  hV hε hd hτ hP hPε hparts
 calc
  2*((G.edgeFinset.card:ℝ)-
    (G.regularityReduced P ε d).edgeFinset.card)=
    (((univ ×ˢ univ).filter
     (fun (x,y)=> G.Adj x y/\
      ¬(G.regularityReduced P ε d).Adj x y)).card:ℝ):=by
   rw [univ_product_univ,mul_sub,filter_and_not,cast_card_sdiff]
   ·norm_cast
    rw [SimpleGraph.two_mul_card_edgeFinset,SimpleGraph.two_mul_card_edgeFinset]
   ·gcongr with xy _
    exact fun hxy=> SimpleGraph.regularityReduced_le hxy
  _< _:=hordered
noncomputable def ak
  (P:Finpartition (univ:Finset V)) (ε d:ℝ):SimpleGraph V where
 Adj x y:=(G.regularityReduced P ε d).Adj x y/\
  x∉aD G ε (P.part x) (P.part y)/\
  y∉aD G ε (P.part y) (P.part x)
 symm.symm _x _y h:=⟨h.1.symm,h.2.2,h.2.1⟩
 loopless.irrefl x h:=(G.regularityReduced P ε d).loopless.irrefl x h.1
theorem g1
  (P:Finpartition (univ:Finset V)) (ε d:ℝ):
  ak G P ε d<=G:=by
 intro x y h
 exact (SimpleGraph.regularityReduced_le h.1)
theorem iH
  (P:Finpartition (univ:Finset V)) (ε d:ℝ):
  ak G P ε d<=G.regularityReduced P ε d:=by
 intro x y h
 exact h.1
theorem a2
  (P:Finpartition (univ:Finset V)) (ε d:ℝ)
  {x y:V} (hxy:(ak G P ε d).Adj x y):
  P.part x≠P.part y/\
   G.IsUniform ε (P.part x) (P.part y)/\
   d<=(G.edgeDensity (P.part x) (P.part y):ℝ):=by
 obtain ⟨_,U,hU,T,hT,hxU,hyT,hUT,hreg,hden⟩:=hxy.1
 have hxpart:P.part x=U:=P.part_eq_of_mem hU hxU
 have hypart:P.part y=T:=P.part_eq_of_mem hT hyT
 rw [hxpart,hypart]
 exact ⟨hUT,hreg,hden⟩
theorem au
  (P:Finpartition (univ:Finset V)) (ε d:ℝ)
  {x y:V} (hxy:(ak G P ε d).Adj x y):
  (d-ε)*(P.part y).card<=
    ((P.part y).filter (G.Adj x)).card/\
   (d-ε)*(P.part x).card<=
    ((P.part x).filter (G.Adj y)).card:=by
 have hden:=(a2 G P ε d hxy).2.2
 have hden':d<=(G.edgeDensity (P.part y) (P.part x):ℝ):=by
  rwa [G.edgeDensity_comm]
 have hx:=eU G
  (P.mem_part (Finset.mem_univ x)) hxy.2.1
 have hy:=eU G
  (P.mem_part (Finset.mem_univ y)) hxy.2.2
 constructor
 ·exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hden ε)
   (Nat.cast_nonneg _)).trans hx
 ·exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hden' ε)
   (Nat.cast_nonneg _)).trans hy
theorem i4
  (P:Finpartition (univ:Finset V))
  (D:Finset (Finset V × Finset V))
  (hD:D⊆P.parts.product P.parts):
  ∑ p∈D,((p.1.card:ℝ)*p.2.card)<=
   (Fintype.card V:ℝ)^2:=by
 calc
  _<=∑ p∈P.parts.product P.parts,((p.1.card:ℝ)*p.2.card):=by
   apply Finset.sum_le_sum_of_subset_of_nonneg hD
   intro p hp _
   positivity
  _=(∑ U∈P.parts,(U.card:ℝ))*
     (∑ T∈P.parts,(T.card:ℝ)):=by
   simp [Finset.sum_product,Finset.sum_mul_sum]
  _=(Fintype.card V:ℝ)^2:=by
   have hsum:∑ U∈P.parts,(U.card:ℝ)=Fintype.card V:=by
    exact_mod_cast P.sum_card_parts
   rw [hsum]
   ring
theorem fr
  (P:Finpartition (univ:Finset V)) (ε d:ℝ)
  [DecidableRel (ak G P ε d).Adj]
  (hε:0<=ε) (hd:2*ε<=d):
  (((univ ×ˢ univ).filter
   (fun (x,y)=> (G.regularityReduced P ε d).Adj x y/\
    ¬(ak G P ε d).Adj x y)).card:ℝ)<=
   2*ε*(Fintype.card V:ℝ)^2:=by
 classical
 let D:=P.parts.offDiag.filter
  (fun p=> G.IsUniform ε p.1 p.2/\d<=(G.edgeDensity p.1 p.2:ℝ))
 let C:Finset V × Finset V->Finset (V × V):=fun p=>
  G.interedges (aD G ε p.1 p.2) p.2∪
   G.interedges p.1 (aD G ε p.2 p.1)
 have hD:D⊆P.parts.product P.parts:=by
  intro p hp
  exact Finset.mem_product.mpr
   ⟨(Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1,
    (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.1⟩
 have hsubset:
   (univ ×ˢ univ).filter
    (fun (x,y)=> (G.regularityReduced P ε d).Adj x y/\
     ¬(ak G P ε d).Adj x y)⊆
    D.biUnion C:=by
  rintro ⟨x,y⟩ hxy
  have hR:=(Finset.mem_filter.mp hxy).2.1
  have hnot:=(Finset.mem_filter.mp hxy).2.2
  have hG:G.Adj x y:=SimpleGraph.regularityReduced_le hR
  have hR0:=hR
  obtain ⟨_,U,hU,T,hT,hxU,hyT,hUT,hreg,hden⟩:=hR
  have hxpart:P.part x=U:=P.part_eq_of_mem hU hxU
  have hypart:P.part y=T:=P.part_eq_of_mem hT hyT
  have hp:(U,T)∈D:=by
   simp [D,Finset.mem_offDiag,hU,hT,hUT,hreg,hden]
  have hbad:
    x∈aD G ε U T\/
    y∈aD G ε T U:=by
   by_contra hgood
   push Not at hgood
   apply hnot
   exact ⟨hR0,by simpa [hxpart,hypart] using hgood.1,
    by simpa [hxpart,hypart] using hgood.2⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨(U,T),hp,?_⟩
  rcases hbad with hbad | hbad
  ·exact Finset.mem_union.mpr<| Or.inl<|
    G.mem_interedges_iff.mpr ⟨hbad,hyT,hG⟩
  ·exact Finset.mem_union.mpr<| Or.inr<|
    G.mem_interedges_iff.mpr ⟨hxU,hbad,hG⟩
 have hpair:∀ p∈D,
   (C p).card<=2*ε*(p.1.card:ℝ)*p.2.card:=by
  intro p hp
  have hreg:G.IsUniform ε p.1 p.2:=(Finset.mem_filter.mp hp).2.1
  have hden:d<=(G.edgeDensity p.1 p.2:ℝ):=
   (Finset.mem_filter.mp hp).2.2
  have hden':2*ε<=(G.edgeDensity p.1 p.2:ℝ):=hd.trans hden
  have hdenrev:2*ε<=(G.edgeDensity p.2 p.1:ℝ):=by
   rwa [G.edgeDensity_comm]
  have hregrev:G.IsUniform ε p.2 p.1:=hreg.symm
  have hleft:=cp G hden' hreg
  have hright:=cp G hdenrev hregrev
  have hright':
    ((G.interedges p.1 (aD G ε p.2 p.1)).card:ℝ)<=
     ε*(p.1.card:ℝ)*p.2.card:=by
   have hswap:
     (G.interedges p.1 (aD G ε p.2 p.1)).card=
      (G.interedges (aD G ε p.2 p.1) p.1).card:=by
    change (Rel.interedges G.Adj p.1 (aD G ε p.2 p.1)).card=
     (Rel.interedges G.Adj (aD G ε p.2 p.1) p.1).card
    have:=G.symm
    exact Rel.card_interedges_comm _ _
   rw [hswap]
   nlinarith [hright]
  have hcard:=Finset.card_union_le
   (G.interedges (aD G ε p.1 p.2) p.2)
   (G.interedges p.1 (aD G ε p.2 p.1))
  have hcard':((C p).card:ℝ)<=
    (G.interedges (aD G ε p.1 p.2) p.2).card+
     (G.interedges p.1 (aD G ε p.2 p.1)).card:=by
   exact_mod_cast hcard
  dsimp [C]
  nlinarith [hcard',hleft,hright']
 calc
  _<=((D.biUnion C).card:ℝ):=by
   exact_mod_cast Finset.card_le_card hsubset
  _<=∑ p∈D,((C p).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
  _<=∑ p∈D,2*ε*(p.1.card:ℝ)*p.2.card:=
   Finset.sum_le_sum hpair
  _=2*ε*∑ p∈D,((p.1.card:ℝ)*p.2.card):=by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro p _
   ring
  _<=2*ε*(Fintype.card V:ℝ)^2:=by
   exact mul_le_mul_of_nonneg_left (i4 P D hD)
    (by linarith)
theorem ip
  (P:Finpartition (univ:Finset V)) (ε d τ:ℝ)
  [DecidableRel (ak G P ε d).Adj]
  (hV:Nonempty V) (hε:0< ε) (hd:2*ε<=d)
  (hτ:0< τ) (hP:P.IsEquipartition)
  (hPε:P.IsUniform G ε)
  (hparts:4/τ<=(P.parts.card:ℝ)):
  2*((G.edgeFinset.card:ℝ)-
   (ak G P ε d).edgeFinset.card)<
   (6*ε+τ/2+4*d)*(Fintype.card V:ℝ)^2:=by
 let R:=G.regularityReduced P ε d
 let H:=ak G P ε d
 have hordered:=fr G P ε d hε.le hd
 have htrim:2*((R.edgeFinset.card:ℝ)-H.edgeFinset.card)<=
   2*ε*(Fintype.card V:ℝ)^2:=by
  calc
   _=(((univ ×ˢ univ).filter
     (fun (x,y)=> R.Adj x y/\¬H.Adj x y)).card:ℝ):=by
    rw [univ_product_univ,mul_sub,filter_and_not,cast_card_sdiff]
    ·norm_cast
     rw [SimpleGraph.two_mul_card_edgeFinset,
      SimpleGraph.two_mul_card_edgeFinset]
    ·gcongr with xy _
     exact fun hxy=> iH G P ε d hxy
   _<=_:=hordered
 have hred:=gh G P ε d τ hV hε
  (by linarith) hτ hP hPε hparts
 dsimp [R,H] at htrim ⊢
 nlinarith [hred,htrim]
open scoped Classical
theorem ek [Nonempty V]
  (ε d τ:ℝ) (l:ℕ)
  (hε:0< ε) (hd:2*ε<=d) (hτ:0< τ)
  (hl:l<=Fintype.card V) (hlarge:4/τ<=(l:ℝ)):
  ∃ P:Finpartition (univ:Finset V),
   P.IsEquipartition/\l<=P.parts.card/\
   P.parts.card<=SzemerediRegularity.bound ε l/\
   P.IsUniform G ε/\
   2*((G.edgeFinset.card:ℝ)-
    (ak G P ε d).edgeFinset.card)<
    (6*ε+τ/2+4*d)*(Fintype.card V:ℝ)^2:=by
 classical
 obtain ⟨P,hP,hPl,hPM,hPε⟩:=szemeredi_regularity G hε hl
 have hparts:4/τ<=(P.parts.card:ℝ):=
  hlarge.trans (by exact_mod_cast hPl)
 exact ⟨P,hP,hPl,hPM,hPε,
  ip G P ε d τ inferInstance
   hε hd hτ hP hPε hparts⟩
end Erdos809
namespace Erdos809
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
 (G:SimpleGraph V) [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] in
theorem eo
  {U W S T:Finset V} {ε d:ℝ}
  (hreg:G.IsUniform ε U W)
  (hden:d<=(G.edgeDensity U W:ℝ))
  (hS:S⊆U) (hT:T⊆W)
  (hSlarge:(#U:ℝ)*ε<=#S)
  (hTlarge:(#W:ℝ)*ε<=#T)
  (hSpos:0< #S) (hTpos:0< #T):
  (d-ε)*#S*#T<=(#(G.interedges S T):ℝ):=by
 have hclose:=hreg hS hT hSlarge hTlarge
 have hlow:d-ε<=(G.edgeDensity S T:ℝ):=by
  rw [abs_sub_lt_iff] at hclose
  linarith
 have hSreal:(0:ℝ)< #S:=by exact_mod_cast hSpos
 have hTreal:(0:ℝ)< #T:=by exact_mod_cast hTpos
 have hformula:
   (G.edgeDensity S T:ℝ)*#S*#T=(#(G.interedges S T):ℝ):=by
  rw [G.edgeDensity_def]
  norm_cast
  push_cast
  field_simp
 nlinarith [mul_nonneg (sub_nonneg.mpr hlow) (le_of_lt hSreal),
  mul_nonneg (sub_nonneg.mpr hlow) (le_of_lt hTreal)]
noncomputable def cu (ε:ℝ) (U T S:Finset V):Finset V:=by
 classical
 exact T.filter (fun y=>
  ((S.filter (G.Adj y)).card:ℝ)<
   ((G.edgeDensity U T:ℝ)-ε)*S.card)
omit [Fintype V] in
theorem jf
  (ε:ℝ) (U T S:Finset V):
  ((G.interedges S (cu G ε U T S)).card:ℝ)<=
   (cu G ε U T S).card*S.card*
    ((G.edgeDensity U T:ℝ)-ε):=by
 classical
 let hsymm:Std.Symm G.Adj:=G.symm
 rw [show #(G.interedges S (cu G ε U T S))=
   #(G.interedges (cu G ε U T S) S) from
   letI:Std.Symm G.Adj:=hsymm
   Rel.card_interedges_comm (r:=G.Adj) S (cu G ε U T S)]
 refine (Nat.cast_le.2<|
  (Finset.card_le_card<| subset_of_eq (Rel.interedges_eq_biUnion _)).trans
   Finset.card_biUnion_le).trans ?_
 simp_rw [Nat.cast_sum,card_map,←nsmul_eq_mul,smul_mul_assoc,
  mul_comm (#S:ℝ)]
 exact Finset.sum_le_card_nsmul _ _ _ fun y hy=>
  (Finset.mem_filter.mp hy).2.le
omit [Fintype V] in
theorem gW
  {ε:ℝ} {U T S:Finset V}
  (hreg:G.IsUniform ε U T) (hS:S⊆U)
  (hSlarge:(#U:ℝ)*ε<=#S) (hSpos:0< #S):
  ((cu G ε U T S).card:ℝ)<=T.card*ε:=by
 classical
 by_contra! hbad
 let B:=cu G ε U T S
 have hBpos:0< B.card:=by
  have:(0:ℝ)<=T.card*ε:=mul_nonneg (Nat.cast_nonneg _) hreg.pos.le
  exact_mod_cast lt_of_le_of_lt this hbad
 have hclose:
   |(G.edgeDensity S B:ℝ)-G.edgeDensity U T|< ε:=
  hreg hS (Finset.filter_subset _ _) hSlarge hbad.le
 have hlower:
   (G.edgeDensity U T:ℝ)-ε< (G.edgeDensity S B:ℝ):=by
  rw [abs_sub_lt_iff] at hclose
  linarith
 have hpositive:(0:ℝ)< #S*#B:=by
  exact mul_pos (by exact_mod_cast hSpos) (by exact_mod_cast hBpos)
 have hcount:
   ((G.edgeDensity U T:ℝ)-ε)*#S*#B<
    (#(G.interedges S B):ℝ):=by
  have hfactor:
    (G.edgeDensity S B:ℝ)*#S*#B=
     (#(G.interedges S B):ℝ):=by
   rw [G.edgeDensity_def]
   norm_cast
   push_cast
   field_simp
  nlinarith
 have hupper:=jf G ε U T S
 dsimp [B] at hcount
 nlinarith
omit [Fintype V] in
theorem iw
  {ε:ℝ} {U T S:Finset V}
  (hreg:G.IsUniform ε U T) (hS:S⊆U)
  (hSlarge:(#U:ℝ)*ε<=#S) (hSpos:0< #S):
  (1-ε)*(T.card:ℝ)<=(T \ cu G ε U T S).card:=by
 have hbad:=gW G hreg hS hSlarge hSpos
 have hsub:cu G ε U T S⊆T:=Finset.filter_subset _ _
 have hcard:=Finset.card_sdiff_add_card_eq_card hsub
 have hcard':((T \ cu G ε U T S).card:ℝ)+
   (cu G ε U T S).card=T.card:=by exact_mod_cast hcard
 nlinarith
noncomputable def b3 (S M T:Finset V):ℕ:=by
 classical
 exact ∑ b∈M,(S.filter (G.Adj b)).card*(T.filter (G.Adj b)).card
omit [Fintype V] in
theorem kV
  {ε d:ℝ} {U M W S T:Finset V}
  (hreg₁:G.IsUniform ε U M) (hreg₂:G.IsUniform ε W M)
  (hden₁:d<=(G.edgeDensity U M:ℝ))
  (hden₂:d<=(G.edgeDensity W M:ℝ))
  (hS:S⊆U) (hT:T⊆W)
  (hSlarge:(#U:ℝ)*ε<=#S)
  (hTlarge:(#W:ℝ)*ε<=#T)
  (hSpos:0< #S) (hTpos:0< #T)
  (hmargin:ε<=d):
  (1-2*ε)*#M*((d-ε)*#S)*((d-ε)*#T)<=
   (b3 G S M T:ℝ):=by
 classical
 let B₁:=cu G ε U M S
 let B₂:=cu G ε W M T
 let B:=M \ (B₁∪B₂)
 have hB₁:(B₁.card:ℝ)<=M.card*ε:=
  gW G hreg₁ hS hSlarge hSpos
 have hB₂:(B₂.card:ℝ)<=M.card*ε:=
  gW G hreg₂ hT hTlarge hTpos
 have hbadsub:B₁∪B₂⊆M:=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
 have hBcard:(1-2*ε)*(M.card:ℝ)<=B.card:=by
  have hc:=Finset.card_sdiff_add_card_eq_card hbadsub
  have hu:=Finset.card_union_le B₁ B₂
  exact_mod_cast (show
   (1-2*ε)*(M.card:ℝ)<=B.card by
    have hc':(B.card:ℝ)+(B₁∪B₂).card=M.card:=by exact_mod_cast hc
    have hu':((B₁∪B₂).card:ℝ)<=B₁.card+B₂.card:=by exact_mod_cast hu
    nlinarith)
 have hBsubset:B⊆M:=Finset.sdiff_subset
 have hterm:∀ b∈B,
   ((d-ε)*#S)*((d-ε)*#T)<=
    ((S.filter (G.Adj b)).card:ℝ)*(T.filter (G.Adj b)).card:=by
  intro b hb
  have hb₁:b∉B₁:=(Finset.mem_sdiff.mp hb).2 ∘ Finset.mem_union_left B₂
  have hb₂:b∉B₂:=(Finset.mem_sdiff.mp hb).2 ∘ Finset.mem_union_right B₁
  have hsdeg:((d-ε)*#S:ℝ)<=(S.filter (G.Adj b)).card:=by
   have hraw:((G.edgeDensity U M:ℝ)-ε)*#S<=
     ((S.filter (G.Adj b)).card:ℝ):=by
    exact le_of_not_gt (fun h=> hb₁ (Finset.mem_filter.mpr
     ⟨hBsubset hb,h⟩))
   nlinarith [show (0:ℝ)<=#S from Nat.cast_nonneg _]
  have htdeg:((d-ε)*#T:ℝ)<=(T.filter (G.Adj b)).card:=by
   have hraw:((G.edgeDensity W M:ℝ)-ε)*#T<=
     ((T.filter (G.Adj b)).card:ℝ):=by
    exact le_of_not_gt (fun h=> hb₂ (Finset.mem_filter.mpr
     ⟨hBsubset hb,h⟩))
   nlinarith [show (0:ℝ)<=#T from Nat.cast_nonneg _]
  exact mul_le_mul hsdeg htdeg
   (mul_nonneg (sub_nonneg.mpr hmargin) (Nat.cast_nonneg _))
   (Nat.cast_nonneg _)
 have hKnonneg:(0:ℝ)<=((d-ε)*#S)*((d-ε)*#T):=by positivity
 calc
  (1-2*ε)*#M*((d-ε)*#S)*((d-ε)*#T)=
    ((1-2*ε)*#M)*(((d-ε)*#S)*((d-ε)*#T)):=by ring
  _<=#B*(((d-ε)*#S)*((d-ε)*#T)):=
   mul_le_mul_of_nonneg_right hBcard hKnonneg
  _<=∑ b∈B,(((S.filter (G.Adj b)).card:ℝ)*(T.filter (G.Adj b)).card):=by
   simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum B
    (fun b=> ((S.filter (G.Adj b)).card:ℝ)*(T.filter (G.Adj b)).card)
    (((d-ε)*#S)*((d-ε)*#T)) hterm
  _<=∑ b∈M,(((S.filter (G.Adj b)).card:ℝ)*(T.filter (G.Adj b)).card):=by
   apply Finset.sum_le_sum_of_subset_of_nonneg hBsubset
   intro b hb _
   positivity
  _=(b3 G S M T:ℝ):=by
   simp [b3,Nat.cast_sum,Nat.cast_mul]
noncomputable def cb (S M N T:Finset V):ℕ:=by
 classical
 exact ∑ bc∈G.interedges M N,
  (S.filter (G.Adj bc.1)).card*(T.filter (G.Adj bc.2)).card
omit [Fintype V] in
theorem lr
  {ε d:ℝ} {U M N W S T:Finset V}
  (hreg₁:G.IsUniform ε U M) (hreg₂:G.IsUniform ε W N)
  (hreg₃:G.IsUniform ε M N)
  (hden₁:d<=(G.edgeDensity U M:ℝ))
  (hden₂:d<=(G.edgeDensity W N:ℝ))
  (hden₃:d<=(G.edgeDensity M N:ℝ))
  (hS:S⊆U) (hT:T⊆W)
  (hSlarge:(#U:ℝ)*ε<=#S)
  (hTlarge:(#W:ℝ)*ε<=#T)
  (hSpos:0< #S) (hTpos:0< #T)
  (hMpos:0< #M) (hNpos:0< #N)
  (hmargin:ε<=d) (hεhalf:ε<=1/2):
  ((d-ε)*((1-ε)*#M)*((1-ε)*#N))*
    (((d-ε)*#S)*((d-ε)*#T))<=
   (cb G S M N T:ℝ):=by
 classical
 let B:=M \ cu G ε U M S
 let C:=N \ cu G ε W N T
 have hBcard:(1-ε)*(M.card:ℝ)<=B.card:=
  iw G hreg₁ hS hSlarge hSpos
 have hCcard:(1-ε)*(N.card:ℝ)<=C.card:=
  iw G hreg₂ hT hTlarge hTpos
 have hBsub:B⊆M:=Finset.sdiff_subset
 have hCsub:C⊆N:=Finset.sdiff_subset
 have hBlarge:(M.card:ℝ)*ε<=B.card:=by
  have hm:(0:ℝ)<=M.card:=Nat.cast_nonneg _
  nlinarith
 have hClarge:(N.card:ℝ)*ε<=C.card:=by
  have hn:(0:ℝ)<=N.card:=Nat.cast_nonneg _
  nlinarith
 have hBpos:0< B.card:=by
  have hm:(0:ℝ)< M.card:=by exact_mod_cast hMpos
  have hhalf:(0:ℝ)<=ε:=hreg₁.pos.le
  have hBpos':(0:ℝ)< B.card:=by nlinarith
  exact_mod_cast hBpos'
 have hCpos:0< C.card:=by
  have hn:(0:ℝ)< N.card:=by exact_mod_cast hNpos
  have hhalf:(0:ℝ)<=ε:=hreg₂.pos.le
  have hCpos':(0:ℝ)< C.card:=by nlinarith
  exact_mod_cast hCpos'
 have hE:
   ((d-ε)*#B*#C:ℝ)<=
    (#(G.interedges B C):ℝ):=
  eo G hreg₃ hden₃
   hBsub hCsub hBlarge hClarge hBpos hCpos
 have hEbound:
   (d-ε)*((1-ε)*#M)*((1-ε)*#N)<=
    (#(G.interedges B C):ℝ):=by
  have hεone:0<=1-ε:=by linarith
  have hdpos:0<=d-ε:=sub_nonneg.mpr hmargin
  calc
   _<=(d-ε)*#B*#C:=by gcongr
   _<=_:=hE
 have hEsub:G.interedges B C⊆G.interedges M N:=
  G.interedges_mono hBsub hCsub
 have hterm:∀ bc∈G.interedges B C,
   ((d-ε)*#S)*((d-ε)*#T)<=
    ((S.filter (G.Adj bc.1)).card:ℝ)*(T.filter (G.Adj bc.2)).card:=by
  intro bc hbc
  have hb:bc.1∈B:=(G.mem_interedges_iff.mp hbc).1
  have hc:bc.2∈C:=(G.mem_interedges_iff.mp hbc).2.1
  have hbM:bc.1∈M:=hBsub hb
  have hcN:bc.2∈N:=hCsub hc
  have hbnot:bc.1∉cu G ε U M S:=(Finset.mem_sdiff.mp hb).2
  have hcnot:bc.2∉cu G ε W N T:=(Finset.mem_sdiff.mp hc).2
  have hsdeg:((d-ε)*#S:ℝ)<=(S.filter (G.Adj bc.1)).card:=by
   have hraw:((G.edgeDensity U M:ℝ)-ε)*#S<=
     ((S.filter (G.Adj bc.1)).card:ℝ):=by
    exact le_of_not_gt (fun h=> hbnot (Finset.mem_filter.mpr ⟨hbM,h⟩))
   nlinarith [show (0:ℝ)<=#S from Nat.cast_nonneg _]
  have htdeg:((d-ε)*#T:ℝ)<=(T.filter (G.Adj bc.2)).card:=by
   have hraw:((G.edgeDensity W N:ℝ)-ε)*#T<=
     ((T.filter (G.Adj bc.2)).card:ℝ):=by
    exact le_of_not_gt (fun h=> hcnot (Finset.mem_filter.mpr ⟨hcN,h⟩))
   nlinarith [show (0:ℝ)<=#T from Nat.cast_nonneg _]
  exact mul_le_mul hsdeg htdeg
   (mul_nonneg (sub_nonneg.mpr hmargin) (Nat.cast_nonneg _))
   (Nat.cast_nonneg _)
 have hKnonneg:(0:ℝ)<=((d-ε)*#S)*((d-ε)*#T):=by positivity
 calc
  ((d-ε)*((1-ε)*#M)*((1-ε)*#N))*
    (((d-ε)*#S)*((d-ε)*#T))<=
    # (G.interedges B C)*(((d-ε)*#S)*((d-ε)*#T)):=
   mul_le_mul_of_nonneg_right hEbound hKnonneg
  _<=∑ bc∈G.interedges B C,
    (((S.filter (G.Adj bc.1)).card:ℝ)*(T.filter (G.Adj bc.2)).card):=by
   simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum (G.interedges B C)
    (fun bc=> ((S.filter (G.Adj bc.1)).card:ℝ)*
     (T.filter (G.Adj bc.2)).card)
    (((d-ε)*#S)*((d-ε)*#T)) hterm
  _<=∑ bc∈G.interedges M N,
    (((S.filter (G.Adj bc.1)).card:ℝ)*(T.filter (G.Adj bc.2)).card):=by
   apply Finset.sum_le_sum_of_subset_of_nonneg hEsub
   intro bc hbc _
   positivity
  _=(cb G S M N T:ℝ):=by
   simp [cb,Nat.cast_sum,Nat.cast_mul]
end Erdos809
namespace Erdos809
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
 (G:SimpleGraph V) [DecidableRel G.Adj]
def e7 (p:V × V):Fin 2->V:=![p.1,p.2]
omit [Fintype V] [DecidableEq V] in
theorem kQ:
  Function.Injective (e7 (V:=V)):=by
 intro p q h
 rcases p with ⟨a,b⟩
 rcases q with ⟨a',b'⟩
 have h0:=congrFun h (0:Fin 2)
 have h1:=congrFun h (1:Fin 2)
 simp [e7] at h0 h1
 subst_vars
 rfl
noncomputable def fd (S T:Finset V):Finset (Fin 2->V):=
 (G.interedges S T).image e7
omit [Fintype V] in
theorem lk (S T:Finset V):
  (fd G S T).card=(G.interedges S T).card:=by
 exact Finset.card_image_of_injective _ kQ
theorem ks (S T:Finset V) (x y:V)
  (hS:∀ a∈S,G.Adj x a) (hT:∀ b∈T,G.Adj b y):
  fd G S T⊆bg G x y 1:=by
 classical
 intro f hf
 obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hf
 rcases p with ⟨a,b⟩
 have hmem:=G.mem_interedges_iff.mp hp
 have hx:G.Adj x a:=hS a hmem.1
 have hy:G.Adj b y:=hT b hmem.2.1
 have hab:G.Adj a b:=hmem.2.2
 simp only [bg,Finset.mem_filter,Finset.mem_univ,true_and]
 refine ⟨?_,?_,?_⟩
 ·simpa [e7] using hx
 ·intro i
  fin_cases i
  simpa [e7] using hab
 ·simpa [e7] using hy
noncomputable def d7 (S M T:Finset V):
  Finset ((V × V) × V):=by
 classical
 exact ((S.product M).product T).filter
  (fun p=> G.Adj p.1.2 p.1.1/\G.Adj p.1.2 p.2)
omit [Fintype V] in
theorem j4 (S M T:Finset V):
  (d7 G S M T).card=b3 G S M T:=by
 classical
 let W:=d7 G S M T
 have hmap:(W:Set ((V × V) × V)).MapsTo (fun p=> p.1.2) M:=by
  intro p hp
  exact (Finset.mem_product.mp (Finset.mem_product.mp
   (Finset.mem_filter.mp hp).1).1).2
 have hfiber (b:V) (hbM:b∈M):
   (W.filter (fun p=> p.1.2=b)).card=
    (S.filter (G.Adj b)).card*(T.filter (G.Adj b)).card:=by
  let N:=(S.filter (G.Adj b)).product (T.filter (G.Adj b))
  let embed:V × V->(V × V) × V:=fun ac=> ((ac.1,b),ac.2)
  have hfiber:W.filter (fun p=> p.1.2=b)=N.image embed:=by
   ext p
   rcases p with ⟨⟨a,b'⟩,c⟩
   simp only [W,d7,Finset.mem_filter,
    Finset.product_eq_sprod,Finset.mem_product,Prod.mk.injEq,
    Finset.mem_image,N,embed]
   constructor<;> aesop
  have hinj:Function.Injective embed:=by
   intro ac ac' h
   exact Prod.ext (congrArg (fun p:(V × V) × V=> p.1.1) h)
    (congrArg (fun p:(V × V) × V=> p.2) h)
  rw [hfiber,Finset.card_image_of_injective _ hinj]
  simp [N]
 calc
  W.card=∑ b∈M,(W.filter (fun p=> p.1.2=b)).card:=
   Finset.card_eq_sum_card_fiberwise hmap
  _=∑ b∈M,(S.filter (G.Adj b)).card*(T.filter (G.Adj b)).card:=by
   apply Finset.sum_congr rfl
   intro b hb
   exact hfiber b hb
  _=b3 G S M T:=by rfl
noncomputable def ev (S M N T:Finset V):
  Finset ((V × V) × (V × V)):=by
 classical
 exact ((S.product M).product (N.product T)).filter
  (fun p=> G.Adj p.1.2 p.1.1/\G.Adj p.1.2 p.2.1/\G.Adj p.2.1 p.2.2)
omit [Fintype V] in
theorem kI (S M N T:Finset V):
  (ev G S M N T).card=cb G S M N T:=by
 classical
 let W:=ev G S M N T
 have hmap:(W:Set ((V × V) × (V × V))).MapsTo
   (fun p=> (p.1.2,p.2.1)) (G.interedges M N):=by
  intro p hp
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  have hmem:=Finset.mem_filter.mp hp
  have hprod:=Finset.mem_product.mp hmem.1
  have hleft:=Finset.mem_product.mp hprod.1
  have hright:=Finset.mem_product.mp hprod.2
  exact G.mem_interedges_iff.mpr ⟨hleft.2,hright.1,hmem.2.2.1⟩
 have hfiber (bc:V × V) (hbc:bc∈G.interedges M N):
   (W.filter (fun p=> (p.1.2,p.2.1)=bc)).card=
    (S.filter (G.Adj bc.1)).card*(T.filter (G.Adj bc.2)).card:=by
  let A:=(S.filter (G.Adj bc.1)).product (T.filter (G.Adj bc.2))
  let embed:V × V->(V × V) × (V × V):=
   fun ad=> ((ad.1,bc.1),(bc.2,ad.2))
  have hfiber:W.filter (fun p=> (p.1.2,p.2.1)=bc)=A.image embed:=by
   ext p
   rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
   have hbc':=G.mem_interedges_iff.mp hbc
   simp only [W,ev,Finset.mem_filter,
    Finset.product_eq_sprod,Finset.mem_product,Prod.mk.injEq,
    Finset.mem_image,A,embed]
   constructor<;> aesop
  have hinj:Function.Injective embed:=by
   intro ad ad' h
   exact Prod.ext
    (congrArg (fun p:(V × V) × (V × V)=> p.1.1) h)
    (congrArg (fun p:(V × V) × (V × V)=> p.2.2) h)
  rw [hfiber,Finset.card_image_of_injective _ hinj]
  simp [A]
 calc
  W.card=∑ bc∈G.interedges M N,
    (W.filter (fun p=> (p.1.2,p.2.1)=bc)).card:=
   Finset.card_eq_sum_card_fiberwise hmap
  _=∑ bc∈G.interedges M N,
     (S.filter (G.Adj bc.1)).card*(T.filter (G.Adj bc.2)).card:=by
   apply Finset.sum_congr rfl
   intro bc hbc
   exact hfiber bc hbc
  _=cb G S M N T:=by rfl
def dg (p:(V × V) × V):Fin 3->V:=
 ![p.1.1,p.1.2,p.2]
omit [Fintype V] [DecidableEq V] in
theorem j3:
  Function.Injective (dg (V:=V)):=by
 intro p q h
 rcases p with ⟨⟨a,b⟩,c⟩
 rcases q with ⟨⟨a',b'⟩,c'⟩
 have h0:=congrFun h (0:Fin 3)
 have h1:=congrFun h (1:Fin 3)
 have h2:=congrFun h (2:Fin 3)
 simp [dg] at h0 h1 h2
 subst_vars
 rfl
noncomputable def dj (S M T:Finset V):Finset (Fin 3->V):=
 (d7 G S M T).image dg
omit [Fintype V] in
theorem kt (S M T:Finset V):
  (dj G S M T).card=b3 G S M T:=by
 rw [dj,
  Finset.card_image_of_injective _ j3]
 exact j4 G S M T
theorem jN (S M T:Finset V) (x y:V)
  (hS:∀ a∈S,G.Adj x a) (hT:∀ c∈T,G.Adj c y):
  dj G S M T⊆bg G x y 2:=by
 classical
 intro f hf
 obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hf
 rcases p with ⟨⟨a,b⟩,c⟩
 have hmem:=Finset.mem_filter.mp hp
 have hprod:=Finset.mem_product.mp hmem.1
 have hleft:=Finset.mem_product.mp hprod.1
 have hx:G.Adj x a:=hS a hleft.1
 have hy:G.Adj c y:=hT c hprod.2
 have hab:G.Adj a b:=G.symm.symm b a hmem.2.1
 have hbc:G.Adj b c:=hmem.2.2
 simp only [bg,Finset.mem_filter,Finset.mem_univ,true_and]
 refine ⟨?_,?_,?_⟩
 ·simpa [dg] using hx
 ·intro i
  fin_cases i
  ·simpa [dg] using hab
  ·simpa [dg] using hbc
 ·simpa [dg] using hy
def cZ (p:(V × V) × (V × V)):Fin 4->V:=
 ![p.1.1,p.1.2,p.2.1,p.2.2]
omit [Fintype V] [DecidableEq V] in
theorem kH:
  Function.Injective (cZ (V:=V)):=by
 intro p q h
 rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
 rcases q with ⟨⟨a',b'⟩,⟨c',d'⟩⟩
 have h0:=congrFun h (0:Fin 4)
 have h1:=congrFun h (1:Fin 4)
 have h2:=congrFun h (2:Fin 4)
 have h3:=congrFun h (3:Fin 4)
 simp [cZ] at h0 h1 h2 h3
 subst_vars
 rfl
noncomputable def dB (S M N T:Finset V):Finset (Fin 4->V):=
 (ev G S M N T).image cZ
omit [Fintype V] in
theorem k4 (S M N T:Finset V):
  (dB G S M N T).card=cb G S M N T:=by
 rw [dB,
  Finset.card_image_of_injective _ kH]
 exact kI G S M N T
theorem kd (S M N T:Finset V) (x y:V)
  (hS:∀ a∈S,G.Adj x a) (hT:∀ d∈T,G.Adj d y):
  dB G S M N T⊆bg G x y 3:=by
 classical
 intro f hf
 obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hf
 rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
 have hmem:=Finset.mem_filter.mp hp
 have hprod:=Finset.mem_product.mp hmem.1
 have hleft:=Finset.mem_product.mp hprod.1
 have hright:=Finset.mem_product.mp hprod.2
 have hx:G.Adj x a:=hS a hleft.1
 have hy:G.Adj d y:=hT d hright.2
 have hab:G.Adj a b:=G.symm.symm b a hmem.2.1
 have hbc:G.Adj b c:=hmem.2.2.1
 have hcd:G.Adj c d:=hmem.2.2.2
 simp only [bg,Finset.mem_filter,Finset.mem_univ,true_and]
 refine ⟨?_,?_,?_⟩
 ·simpa [cZ] using hx
 ·intro i
  fin_cases i
  ·simpa [cZ] using hab
  ·simpa [cZ] using hbc
  ·simpa [cZ] using hcd
 ·simpa [cZ] using hy
theorem g5 (S T F:Finset V) (x y:V)
  (hS:∀ a∈S,G.Adj x a) (hT:∀ b∈T,G.Adj b y)
  (hxy:x≠y)
  (hcount:
   (2*2+2*(insert x (insert y F)).card)*Fintype.card V^1<
    (G.interedges S T).card):
  ∃ f∈fd G S T,
   az G x y 1 f/\∀ i,f i∉F:=by
 apply bA G F x y 1 (fd G S T)
  (ks G S T x y hS hT) hxy
 simpa [lk] using hcount
theorem ij (S M T F:Finset V) (x y:V)
  (hS:∀ a∈S,G.Adj x a) (hT:∀ c∈T,G.Adj c y)
  (hxy:x≠y)
  (hcount:
   (3*3+3*(insert x (insert y F)).card)*Fintype.card V^2<
    b3 G S M T):
  ∃ f∈dj G S M T,
   az G x y 2 f/\∀ i,f i∉F:=by
 apply bA G F x y 2 (dj G S M T)
  (jN G S M T x y hS hT) hxy
 simpa [kt] using hcount
theorem ik (S M N T F:Finset V) (x y:V)
  (hS:∀ a∈S,G.Adj x a) (hT:∀ d∈T,G.Adj d y)
  (hxy:x≠y)
  (hcount:
   (4*4+4*(insert x (insert y F)).card)*Fintype.card V^3<
    cb G S M N T):
  ∃ f∈dB G S M N T,
   az G x y 3 f/\∀ i,f i∉F:=by
 apply bA G F x y 3 (dB G S M N T)
  (kd G S M N T x y hS hT) hxy
 simpa [k4] using hcount
end Erdos809
namespace Erdos809
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
 (G:SimpleGraph V) [DecidableRel G.Adj]
theorem iQ
  (P:Finpartition (univ:Finset V)) {ε d:ℝ}
  (hε:0< ε) (hd:2*ε<=d)
  (x₀ x₁ x₂ x₃:V)
  (h₀₁:(ak G P ε d).Adj x₀ x₁)
  (h₁₂:(ak G P ε d).Adj x₁ x₂)
  (h₂₃:(ak G P ε d).Adj x₂ x₃)
  (hends:x₀≠x₃) (F:Finset V)
  (hthreshold:
   (((2*2+2*(insert x₀ (insert x₃ F)).card)*
    Fintype.card V^1:ℕ):ℝ)<
    (d-ε)*
     ((P.part x₁).filter (G.Adj x₀)).card*
     ((P.part x₂).filter (G.Adj x₃)).card):
  ∃ f:Fin 2->V,
   az G x₀ x₃ 1 f/\∀ i,f i∉F:=by
 classical
 let U:=P.part x₁
 let W:=P.part x₂
 let S:=U.filter (G.Adj x₀)
 let T:=W.filter (G.Adj x₃)
 have hpair:=a2 G P ε d h₁₂
 have hSbase:=(au G P ε d h₀₁).1
 have hTbase:=(au G P ε d h₂₃).2
 have hUpos:0< U.card:=
  Finset.card_pos.mpr ⟨x₁,P.mem_part (Finset.mem_univ _)⟩
 have hWpos:0< W.card:=
  Finset.card_pos.mpr ⟨x₂,P.mem_part (Finset.mem_univ _)⟩
 have hSlarge:(U.card:ℝ)*ε<=S.card:=by
  have hεd:ε<=d-ε:=by linarith
  have hm:=mul_le_mul_of_nonneg_right hεd (Nat.cast_nonneg U.card)
  dsimp [U,S] at hSbase ⊢
  nlinarith
 have hTlarge:(W.card:ℝ)*ε<=T.card:=by
  have hεd:ε<=d-ε:=by linarith
  have hm:=mul_le_mul_of_nonneg_right hεd (Nat.cast_nonneg W.card)
  dsimp [W,T] at hTbase ⊢
  nlinarith
 have hSpos:0< S.card:=by
  have hpositive:(0:ℝ)< (U.card:ℝ)*ε:=
   mul_pos (by exact_mod_cast hUpos) hε
  have:(0:ℝ)< S.card:=lt_of_lt_of_le hpositive hSlarge
  exact_mod_cast this
 have hTpos:0< T.card:=by
  have hpositive:(0:ℝ)< (W.card:ℝ)*ε:=
   mul_pos (by exact_mod_cast hWpos) hε
  have:(0:ℝ)< T.card:=lt_of_lt_of_le hpositive hTlarge
  exact_mod_cast this
 have hcountLower:
   (d-ε)*(S.card:ℝ)*T.card<=
    (G.interedges S T).card:=
  eo G hpair.2.1 hpair.2.2
   (Finset.filter_subset _ _) (Finset.filter_subset _ _)
   hSlarge hTlarge hSpos hTpos
 have hcount:
   (2*2+2*(insert x₀ (insert x₃ F)).card)*
    Fintype.card V^1< (G.interedges S T).card:=by
  exact_mod_cast lt_of_lt_of_le hthreshold hcountLower
 obtain ⟨f,_,hf,havoid⟩:=
  g5 G S T F x₀ x₃
   (by intro a ha;exact (Finset.mem_filter.mp ha).2)
   (by intro b hb;exact G.symm.symm _ _ (Finset.mem_filter.mp hb).2)
   hends hcount
 exact ⟨f,hf,havoid⟩
theorem i2
  (P:Finpartition (univ:Finset V)) {ε d:ℝ}
  (hε:0< ε) (hd:2*ε<=d)
  (x₀ x₁ x₂ x₃ x₄:V)
  (h₀₁:(ak G P ε d).Adj x₀ x₁)
  (h₁₂:(ak G P ε d).Adj x₁ x₂)
  (h₂₃:(ak G P ε d).Adj x₂ x₃)
  (h₃₄:(ak G P ε d).Adj x₃ x₄)
  (hends:x₀≠x₄) (F:Finset V)
  (hthreshold:
   (((3*3+3*(insert x₀ (insert x₄ F)).card)*
    Fintype.card V^2:ℕ):ℝ)<
    (1-2*ε)*(P.part x₂).card*
     ((d-ε)*((P.part x₁).filter (G.Adj x₀)).card)*
     ((d-ε)*((P.part x₃).filter (G.Adj x₄)).card)):
  ∃ f:Fin 3->V,
   az G x₀ x₄ 2 f/\∀ i,f i∉F:=by
 classical
 let U:=P.part x₁
 let M:=P.part x₂
 let W:=P.part x₃
 let S:=U.filter (G.Adj x₀)
 let T:=W.filter (G.Adj x₄)
 have hpair₁:=a2 G P ε d h₁₂
 have hpair₂:=a2 G P ε d h₂₃.symm
 have hSbase:=(au G P ε d h₀₁).1
 have hTbase:=(au G P ε d h₃₄).2
 have hUpos:0< U.card:=
  Finset.card_pos.mpr ⟨x₁,P.mem_part (Finset.mem_univ _)⟩
 have hWpos:0< W.card:=
  Finset.card_pos.mpr ⟨x₃,P.mem_part (Finset.mem_univ _)⟩
 have hSlarge:(U.card:ℝ)*ε<=S.card:=by
  have hεd:ε<=d-ε:=by linarith
  have hm:=mul_le_mul_of_nonneg_right hεd (Nat.cast_nonneg U.card)
  dsimp [U,S] at hSbase ⊢
  nlinarith
 have hTlarge:(W.card:ℝ)*ε<=T.card:=by
  have hεd:ε<=d-ε:=by linarith
  have hm:=mul_le_mul_of_nonneg_right hεd (Nat.cast_nonneg W.card)
  dsimp [W,T] at hTbase ⊢
  nlinarith
 have hSpos:0< S.card:=by
  have hpositive:(0:ℝ)< (U.card:ℝ)*ε:=
   mul_pos (by exact_mod_cast hUpos) hε
  have:(0:ℝ)< S.card:=lt_of_lt_of_le hpositive hSlarge
  exact_mod_cast this
 have hTpos:0< T.card:=by
  have hpositive:(0:ℝ)< (W.card:ℝ)*ε:=
   mul_pos (by exact_mod_cast hWpos) hε
  have:(0:ℝ)< T.card:=lt_of_lt_of_le hpositive hTlarge
  exact_mod_cast this
 have hcountLower:
   (1-2*ε)*(M.card:ℝ)*((d-ε)*S.card)*
    ((d-ε)*T.card)<=(b3 G S M T:ℝ):=
  kV G hpair₁.2.1 hpair₂.2.1
   hpair₁.2.2 hpair₂.2.2
   (Finset.filter_subset _ _) (Finset.filter_subset _ _)
   hSlarge hTlarge hSpos hTpos (by linarith)
 have hcount:
   (3*3+3*(insert x₀ (insert x₄ F)).card)*
    Fintype.card V^2< b3 G S M T:=by
  exact_mod_cast lt_of_lt_of_le hthreshold hcountLower
 obtain ⟨f,_,hf,havoid⟩:=
  ij G S M T F x₀ x₄
   (by intro a ha;exact (Finset.mem_filter.mp ha).2)
   (by intro b hb;exact G.symm.symm _ _ (Finset.mem_filter.mp hb).2)
   hends hcount
 exact ⟨f,hf,havoid⟩
theorem i3
  (P:Finpartition (univ:Finset V)) {ε d:ℝ}
  (hε:0< ε) (hd:2*ε<=d) (hεhalf:ε<=1/2)
  (x₀ x₁ x₂ x₃ x₄ x₅:V)
  (h₀₁:(ak G P ε d).Adj x₀ x₁)
  (h₁₂:(ak G P ε d).Adj x₁ x₂)
  (h₂₃:(ak G P ε d).Adj x₂ x₃)
  (h₃₄:(ak G P ε d).Adj x₃ x₄)
  (h₄₅:(ak G P ε d).Adj x₄ x₅)
  (hends:x₀≠x₅) (F:Finset V)
  (hthreshold:
   (((4*4+4*(insert x₀ (insert x₅ F)).card)*
    Fintype.card V^3:ℕ):ℝ)<
    ((d-ε)*((1-ε)*(P.part x₂).card)*
     ((1-ε)*(P.part x₃).card))*
     (((d-ε)*((P.part x₁).filter (G.Adj x₀)).card)*
      ((d-ε)*((P.part x₄).filter (G.Adj x₅)).card))):
  ∃ f:Fin 4->V,
   az G x₀ x₅ 3 f/\∀ i,f i∉F:=by
 classical
 let U:=P.part x₁
 let M:=P.part x₂
 let N:=P.part x₃
 let W:=P.part x₄
 let S:=U.filter (G.Adj x₀)
 let T:=W.filter (G.Adj x₅)
 have hpair₁:=a2 G P ε d h₁₂
 have hpair₂:=a2 G P ε d h₃₄.symm
 have hpair₃:=a2 G P ε d h₂₃
 have hSbase:=(au G P ε d h₀₁).1
 have hTbase:=(au G P ε d h₄₅).2
 have hUpos:0< U.card:=
  Finset.card_pos.mpr ⟨x₁,P.mem_part (Finset.mem_univ _)⟩
 have hWpos:0< W.card:=
  Finset.card_pos.mpr ⟨x₄,P.mem_part (Finset.mem_univ _)⟩
 have hMpos:0< M.card:=
  Finset.card_pos.mpr ⟨x₂,P.mem_part (Finset.mem_univ _)⟩
 have hNpos:0< N.card:=
  Finset.card_pos.mpr ⟨x₃,P.mem_part (Finset.mem_univ _)⟩
 have hSlarge:(U.card:ℝ)*ε<=S.card:=by
  have hεd:ε<=d-ε:=by linarith
  have hm:=mul_le_mul_of_nonneg_right hεd (Nat.cast_nonneg U.card)
  dsimp [U,S] at hSbase ⊢
  nlinarith
 have hTlarge:(W.card:ℝ)*ε<=T.card:=by
  have hεd:ε<=d-ε:=by linarith
  have hm:=mul_le_mul_of_nonneg_right hεd (Nat.cast_nonneg W.card)
  dsimp [W,T] at hTbase ⊢
  nlinarith
 have hSpos:0< S.card:=by
  have hpositive:(0:ℝ)< (U.card:ℝ)*ε:=
   mul_pos (by exact_mod_cast hUpos) hε
  have:(0:ℝ)< S.card:=lt_of_lt_of_le hpositive hSlarge
  exact_mod_cast this
 have hTpos:0< T.card:=by
  have hpositive:(0:ℝ)< (W.card:ℝ)*ε:=
   mul_pos (by exact_mod_cast hWpos) hε
  have:(0:ℝ)< T.card:=lt_of_lt_of_le hpositive hTlarge
  exact_mod_cast this
 have hcountLower:
   ((d-ε)*((1-ε)*(M.card:ℝ))*
    ((1-ε)*N.card))*
    (((d-ε)*S.card)*((d-ε)*T.card))<=
     (cb G S M N T:ℝ):=
  lr G hpair₁.2.1 hpair₂.2.1 hpair₃.2.1
   hpair₁.2.2 hpair₂.2.2 hpair₃.2.2
   (Finset.filter_subset _ _) (Finset.filter_subset _ _)
   hSlarge hTlarge hSpos hTpos hMpos hNpos
   (by linarith) hεhalf
 have hcount:
   (4*4+4*(insert x₀ (insert x₅ F)).card)*
    Fintype.card V^3< cb G S M N T:=by
  exact_mod_cast lt_of_lt_of_le hthreshold hcountLower
 obtain ⟨f,_,hf,havoid⟩:=
  ik G S M N T F x₀ x₅
   (by intro a ha;exact (Finset.mem_filter.mp ha).2)
   (by intro b hb;exact G.symm.symm _ _ (Finset.mem_filter.mp hb).2)
   hends hcount
 exact ⟨f,hf,havoid⟩
theorem fD
  (P:Finpartition (univ:Finset V)) {ε d:ℝ} (m:ℕ)
  (hε:0< ε) (hd:2*ε<=d)
  (hmin:∀ x:V,m<=(P.part x).card)
  (hbig:(14:ℝ)*Fintype.card V<
   (d-ε)^3*(m:ℝ)^2)
  (x₀ x₁ x₂ x₃:V)
  (h₀₁:(ak G P ε d).Adj x₀ x₁)
  (h₁₂:(ak G P ε d).Adj x₁ x₂)
  (h₂₃:(ak G P ε d).Adj x₂ x₃)
  (hends:x₀≠x₃) (F:Finset V) (hF:F.card<=3):
  ∃ f:Fin 2->V,
   az G x₀ x₃ 1 f/\∀ i,f i∉F:=by
 have hd0:0<=d-ε:=by linarith
 have hS:(d-ε)*(m:ℝ)<=
   ((P.part x₁).filter (G.Adj x₀)).card:=
  (mul_le_mul_of_nonneg_left (by exact_mod_cast hmin x₁) hd0).trans
   (au G P ε d h₀₁).1
 have hT:(d-ε)*(m:ℝ)<=
   ((P.part x₂).filter (G.Adj x₃)).card:=
  (mul_le_mul_of_nonneg_left (by exact_mod_cast hmin x₂) hd0).trans
   (au G P ε d h₂₃).2
 have hK:2*2+2*(insert x₀ (insert x₃ F)).card<=14:=by
  have h₁:=Finset.card_insert_le x₃ F
  have h₂:=Finset.card_insert_le x₀ (insert x₃ F)
  omega
 have hKcast:
   (((2*2+2*(insert x₀ (insert x₃ F)).card)*
     Fintype.card V^1:ℕ):ℝ)<=14*Fintype.card V:=by
  have hnat:
    (2*2+2*(insert x₀ (insert x₃ F)).card)*
     Fintype.card V^1<=14*Fintype.card V:=by
   simpa using Nat.mul_le_mul_right (Fintype.card V) hK
  exact_mod_cast hnat
 have hcoefficient:
   (d-ε)^3*(m:ℝ)^2<=
    (d-ε)*
     ((P.part x₁).filter (G.Adj x₀)).card*
     ((P.part x₂).filter (G.Adj x₃)).card:=by
  calc
   _=(d-ε)*((d-ε)*(m:ℝ))*
     ((d-ε)*(m:ℝ)):=by ring
   _<=_:=by gcongr
 exact iQ G P hε hd
  x₀ x₁ x₂ x₃ h₀₁ h₁₂ h₂₃ hends F
   (lt_of_le_of_lt hKcast (hbig.trans_le hcoefficient))
theorem fO
  (P:Finpartition (univ:Finset V)) {ε d:ℝ} (m:ℕ)
  (hε:0< ε) (hd:2*ε<=d) (hεhalf:ε<=1/2)
  (hmin:∀ x:V,m<=(P.part x).card)
  (hbig:(24:ℝ)*(Fintype.card V:ℝ)^2<
   (1-2*ε)*(d-ε)^4*(m:ℝ)^3)
  (x₀ x₁ x₂ x₃ x₄:V)
  (h₀₁:(ak G P ε d).Adj x₀ x₁)
  (h₁₂:(ak G P ε d).Adj x₁ x₂)
  (h₂₃:(ak G P ε d).Adj x₂ x₃)
  (h₃₄:(ak G P ε d).Adj x₃ x₄)
  (hends:x₀≠x₄) (F:Finset V) (hF:F.card<=3):
  ∃ f:Fin 3->V,
   az G x₀ x₄ 2 f/\∀ i,f i∉F:=by
 have hd0:0<=d-ε:=by linarith
 have hcoef0:0<=1-2*ε:=by linarith
 have hS:(d-ε)*(m:ℝ)<=
   ((P.part x₁).filter (G.Adj x₀)).card:=
  (mul_le_mul_of_nonneg_left (by exact_mod_cast hmin x₁) hd0).trans
   (au G P ε d h₀₁).1
 have hT:(d-ε)*(m:ℝ)<=
   ((P.part x₃).filter (G.Adj x₄)).card:=
  (mul_le_mul_of_nonneg_left (by exact_mod_cast hmin x₃) hd0).trans
   (au G P ε d h₃₄).2
 have hM:(m:ℝ)<=(P.part x₂).card:=by exact_mod_cast hmin x₂
 have hK:3*3+3*(insert x₀ (insert x₄ F)).card<=24:=by
  have h₁:=Finset.card_insert_le x₄ F
  have h₂:=Finset.card_insert_le x₀ (insert x₄ F)
  omega
 have hKcast:
   (((3*3+3*(insert x₀ (insert x₄ F)).card)*
     Fintype.card V^2:ℕ):ℝ)<=
    24*(Fintype.card V:ℝ)^2:=by
  have hnat:=Nat.mul_le_mul_right (Fintype.card V^2) hK
  exact_mod_cast hnat
 have hcoefficient:
   (1-2*ε)*(d-ε)^4*(m:ℝ)^3<=
    (1-2*ε)*(P.part x₂).card*
     ((d-ε)*((P.part x₁).filter (G.Adj x₀)).card)*
     ((d-ε)*((P.part x₃).filter (G.Adj x₄)).card):=by
  calc
   _=(1-2*ε)*(m:ℝ)*
     ((d-ε)*((d-ε)*(m:ℝ)))*
     ((d-ε)*((d-ε)*(m:ℝ))):=by ring
   _<=_:=by gcongr
 exact i2 G P hε hd
  x₀ x₁ x₂ x₃ x₄ h₀₁ h₁₂ h₂₃ h₃₄ hends F
   (lt_of_le_of_lt hKcast (hbig.trans_le hcoefficient))
theorem fP
  (P:Finpartition (univ:Finset V)) {ε d:ℝ} (m:ℕ)
  (hε:0< ε) (hd:2*ε<=d) (hεhalf:ε<=1/2)
  (hmin:∀ x:V,m<=(P.part x).card)
  (hbig:(36:ℝ)*(Fintype.card V:ℝ)^3<
   (d-ε)^5*(1-ε)^2*(m:ℝ)^4)
  (x₀ x₁ x₂ x₃ x₄ x₅:V)
  (h₀₁:(ak G P ε d).Adj x₀ x₁)
  (h₁₂:(ak G P ε d).Adj x₁ x₂)
  (h₂₃:(ak G P ε d).Adj x₂ x₃)
  (h₃₄:(ak G P ε d).Adj x₃ x₄)
  (h₄₅:(ak G P ε d).Adj x₄ x₅)
  (hends:x₀≠x₅) (F:Finset V) (hF:F.card<=3):
  ∃ f:Fin 4->V,
   az G x₀ x₅ 3 f/\∀ i,f i∉F:=by
 have hd0:0<=d-ε:=by linarith
 have hcoef0:0<=1-ε:=by linarith
 have hS:(d-ε)*(m:ℝ)<=
   ((P.part x₁).filter (G.Adj x₀)).card:=
  (mul_le_mul_of_nonneg_left (by exact_mod_cast hmin x₁) hd0).trans
   (au G P ε d h₀₁).1
 have hT:(d-ε)*(m:ℝ)<=
   ((P.part x₄).filter (G.Adj x₅)).card:=
  (mul_le_mul_of_nonneg_left (by exact_mod_cast hmin x₄) hd0).trans
   (au G P ε d h₄₅).2
 have hM:(m:ℝ)<=(P.part x₂).card:=by exact_mod_cast hmin x₂
 have hN:(m:ℝ)<=(P.part x₃).card:=by exact_mod_cast hmin x₃
 have hK:4*4+4*(insert x₀ (insert x₅ F)).card<=36:=by
  have h₁:=Finset.card_insert_le x₅ F
  have h₂:=Finset.card_insert_le x₀ (insert x₅ F)
  omega
 have hKcast:
   (((4*4+4*(insert x₀ (insert x₅ F)).card)*
     Fintype.card V^3:ℕ):ℝ)<=
    36*(Fintype.card V:ℝ)^3:=by
  have hnat:=Nat.mul_le_mul_right (Fintype.card V^3) hK
  exact_mod_cast hnat
 have hcoefficient:
   (d-ε)^5*(1-ε)^2*(m:ℝ)^4<=
    ((d-ε)*((1-ε)*(P.part x₂).card)*
     ((1-ε)*(P.part x₃).card))*
     (((d-ε)*((P.part x₁).filter (G.Adj x₀)).card)*
      ((d-ε)*((P.part x₄).filter (G.Adj x₅)).card)):=by
  calc
   _=((d-ε)*((1-ε)*(m:ℝ))*
     ((1-ε)*(m:ℝ)))*
     (((d-ε)*((d-ε)*(m:ℝ)))*
      ((d-ε)*((d-ε)*(m:ℝ)))):=by ring
   _<=_:=by gcongr
 exact i3 G P hε hd hεhalf
  x₀ x₁ x₂ x₃ x₄ x₅ h₀₁ h₁₂ h₂₃ h₃₄ h₄₅ hends F
   (lt_of_le_of_lt hKcast (hbig.trans_le hcoefficient))
end Erdos809
namespace Erdos809
variable {V:Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] in
theorem dM (G H:SimpleGraph V) (hHG:H<=G)
  (a b c d:V)
  (hab:H.Adj a b) (hbc:H.Adj b c) (hcd:H.Adj c d)
  (hac:a≠c) (had:a≠d) (hbd:b≠d)
  (f:Fin 3->V)
  (hf:az G d a 2 f)
  (havoid:∀ i,f i∉({b,c}:Finset V)):
  ∃ (w:Fin 7->V) (_hw:am G w),
   Function.Injective w/\
   s(w 0,w (0+1))=s(a,b)/\
   s(w 2,w (2+1))=s(c,d):=by
 rcases hf with ⟨hda,hfinj,hends,hdp,hsteps,hra⟩
 have habG:G.Adj a b:=hHG hab
 have hbcG:G.Adj b c:=hHG hbc
 have hcdG:G.Adj c d:=hHG hcd
 have hpq:G.Adj (f 0) (f 1):=by simpa using hsteps 0
 have hqr:G.Adj (f 1) (f 2):=by simpa using hsteps 1
 have hba:b≠a:=G.ne_of_adj habG |>.symm
 have hcb:c≠b:=G.ne_of_adj hbcG |>.symm
 have hdc:d≠c:=G.ne_of_adj hcdG |>.symm
 have hpa:f 0≠a:=(hends 0).2
 have ⟨hpb,hpc⟩:f 0≠b/\f 0≠c:=by simpa using havoid 0
 have hpd:f 0≠d:=(hends 0).1
 have hqa:f 1≠a:=(hends 1).2
 have ⟨hqb,hqc⟩:f 1≠b/\f 1≠c:=by simpa using havoid 1
 have hqd:f 1≠d:=(hends 1).1
 have hra':f 2≠a:=(hends 2).2
 have ⟨hrb,hrc⟩:f 2≠b/\f 2≠c:=by simpa using havoid 2
 have hrd:f 2≠d:=(hends 2).1
 have hpqne:f 0≠f 1:=hfinj.ne (by decide)
 have hprne:f 0≠f 2:=hfinj.ne (by decide)
 have hqrne:f 1≠f 2:=hfinj.ne (by decide)
 have hra2:G.Adj (f 2) a:=by simpa using hra
 let w:Fin 7->V:=![a,b,c,d,f 0,f 1,f 2]
 have hw:am G w:=by
  intro i
  fin_cases i<;> simp [w,habG,hbcG,hcdG,hdp,hpq,hqr,hra2]
 have hwinj:Function.Injective w:=by
  intro i j hij
  fin_cases i<;> fin_cases j<;> simp [w] at hij ⊢<;> grind
 exact ⟨w,hw,hwinj,by simp [w],by simp [w]⟩
omit [Fintype V] in
theorem g0 (G H:SimpleGraph V) (hHG:H<=G)
  (a b x c d:V)
  (hab:H.Adj a b) (hbx:H.Adj b x)
  (hxc:H.Adj x c) (hcd:H.Adj c d)
  (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d)
  (hxa:x≠a) (hxd:x≠d)
  (f:Fin 2->V) (hf:az G d a 1 f)
  (havoid:∀ i,f i∉({b,x,c}:Finset V)):
  ∃ (w:Fin 7->V) (_hw:am G w),
   Function.Injective w/\
   s(w 0,w (0+1))=s(a,b)/\
   s(w 3,w (3+1))=s(c,d):=by
 rcases hf with ⟨hda,hfinj,hends,hdp,hsteps,hqa⟩
 have habG:G.Adj a b:=hHG hab
 have hbxG:G.Adj b x:=hHG hbx
 have hxcG:G.Adj x c:=hHG hxc
 have hcdG:G.Adj c d:=hHG hcd
 have hpq:G.Adj (f 0) (f 1):=by simpa using hsteps 0
 have hqa':G.Adj (f 1) a:=by simpa using hqa
 have hba:b≠a:=G.ne_of_adj habG |>.symm
 have hxb:x≠b:=G.ne_of_adj hbxG |>.symm
 have hcx:c≠x:=G.ne_of_adj hxcG |>.symm
 have hdc:d≠c:=G.ne_of_adj hcdG |>.symm
 have hpa:f 0≠a:=(hends 0).2
 have hpd:f 0≠d:=(hends 0).1
 have ⟨hpb,hpx,hpc⟩:f 0≠b/\f 0≠x/\f 0≠c:=by
  simpa using havoid 0
 have hqa_ne:f 1≠a:=(hends 1).2
 have hqd:f 1≠d:=(hends 1).1
 have ⟨hqb,hqx,hqc⟩:f 1≠b/\f 1≠x/\f 1≠c:=by
  simpa using havoid 1
 have hpqne:f 0≠f 1:=hfinj.ne (by decide)
 let w:Fin 7->V:=![a,b,x,c,d,f 0,f 1]
 have hw:am G w:=by
  intro i
  fin_cases i<;> simp [w,habG,hbxG,hxcG,hcdG,hdp,hpq,hqa']
 have hwinj:Function.Injective w:=by
  intro i j hij
  fin_cases i<;> fin_cases j<;> simp [w] at hij ⊢<;> grind
 exact ⟨w,hw,hwinj,by simp [w],by simp [w]⟩
omit [Fintype V] in
theorem eE (G H:SimpleGraph V)
  (hHG:H<=G) (v:Fin 7->V) (hv:am H v)
  (h03:v 0≠v 3) (h04:v 0≠v 4)
  (h13:v 1≠v 3) (h14:v 1≠v 4)
  (hnormal:v 2≠v 0->v 2≠v 4->
   ∃ f:Fin 2->V,
    az G (v 4) (v 0) 1 f/\
    ∀ i,f i∉({v 1,v 2,v 3}:Finset V))
  (ha:v 2=v 0->
   ∃ f:Fin 3->V,
    az G (v 4) (v 1) 2 f/\
    ∀ i,f i∉({v 0,v 3}:Finset V))
  (hd:v 2=v 4->
   ∃ f:Fin 3->V,
    az G (v 3) (v 0) 2 f/\
    ∀ i,f i∉({v 1,v 4}:Finset V)):
  ∃ (w:Fin 7->V) (_hw:am G w),
   Function.Injective w/\∃ i j:Fin 7,
    s(w i,w (i+1))=s(v 0,v (0+1))/\
    s(w j,w (j+1))=s(v 3,v (3+1)):=by
 have h01:H.Adj (v 0) (v 1):=by simpa using hv 0
 have h12:H.Adj (v 1) (v 2):=by simpa using hv 1
 have h23:H.Adj (v 2) (v 3):=by simpa using hv 2
 have h34:H.Adj (v 3) (v 4):=by simpa using hv 3
 by_cases hxa:v 2=v 0
 ·have hac:H.Adj (v 0) (v 3):=by simpa [hxa] using h23
  obtain ⟨f,hf,havoid⟩:=ha hxa
  obtain ⟨w,hw,hwinj,he,hf'⟩:=
   dM G H hHG
    (v 1) (v 0) (v 3) (v 4)
    (H.symm.symm (v 0) (v 1) h01) hac h34
    h13 h14 h04 f hf havoid
  refine ⟨w,hw,hwinj,0,2,?_,?_⟩
  ·simpa [Sym2.eq_swap] using he
  ·simpa using hf'
 by_cases hxd:v 2=v 4
 ·have hbd:H.Adj (v 1) (v 4):=by simpa [hxd] using h12
  obtain ⟨f,hf,havoid⟩:=hd hxd
  obtain ⟨w,hw,hwinj,he,hf'⟩:=
   dM G H hHG
    (v 0) (v 1) (v 4) (v 3)
    h01 hbd (H.symm.symm (v 3) (v 4) h34)
    h04 h03 h13 f hf havoid
  refine ⟨w,hw,hwinj,0,2,?_,?_⟩
  ·simpa using he
  ·simpa [Sym2.eq_swap] using hf'
 ·obtain ⟨f,hf,havoid⟩:=hnormal hxa hxd
  obtain ⟨w,hw,hwinj,he,hf'⟩:=
   g0 G H hHG
    (v 0) (v 1) (v 2) (v 3) (v 4)
    h01 h12 h23 h34 h03 h04 h13 h14 hxa hxd f hf havoid
  refine ⟨w,hw,hwinj,0,3,?_,?_⟩
  ·simpa using he
  ·simpa using hf'
omit [Fintype V] [DecidableEq V] in
theorem jH (G H:SimpleGraph V) (hHG:H<=G)
  (a b c:V) (hab:H.Adj a b) (hac:H.Adj a c) (hbc:b≠c)
  (f:Fin 4->V) (hf:az G b c 3 f)
  (havoid:∀ i,f i≠a):
  ∃ (w:Fin 7->V) (_hw:am G w),
   Function.Injective w/\
   s(w 0,w (0+1))=s(a,b)/\
   s(w 6,w (6+1))=s(a,c):=by
 rcases hf with ⟨hbc',hfinj,hends,hbp,hsteps,hsc⟩
 have habG:G.Adj a b:=hHG hab
 have hacG:G.Adj a c:=hHG hac
 have hba:b≠a:=G.ne_of_adj habG |>.symm
 have hca:c≠a:=G.ne_of_adj hacG |>.symm
 have hpq:G.Adj (f 0) (f 1):=by simpa using hsteps 0
 have hqr:G.Adj (f 1) (f 2):=by simpa using hsteps 1
 have hrs:G.Adj (f 2) (f 3):=by simpa using hsteps 2
 have hsc':G.Adj (f 3) c:=by simpa using hsc
 have hp0b:f 0≠b:=(hends 0).1
 have hp0c:f 0≠c:=(hends 0).2
 have hp0a:f 0≠a:=havoid 0
 have hp1b:f 1≠b:=(hends 1).1
 have hp1c:f 1≠c:=(hends 1).2
 have hp1a:f 1≠a:=havoid 1
 have hp2b:f 2≠b:=(hends 2).1
 have hp2c:f 2≠c:=(hends 2).2
 have hp2a:f 2≠a:=havoid 2
 have hp3b:f 3≠b:=(hends 3).1
 have hp3c:f 3≠c:=(hends 3).2
 have hp3a:f 3≠a:=havoid 3
 have h01:f 0≠f 1:=hfinj.ne (by decide)
 have h02:f 0≠f 2:=hfinj.ne (by decide)
 have h03:f 0≠f 3:=hfinj.ne (by decide)
 have h12:f 1≠f 2:=hfinj.ne (by decide)
 have h13:f 1≠f 3:=hfinj.ne (by decide)
 have h23:f 2≠f 3:=hfinj.ne (by decide)
 let w:Fin 7->V:=![a,b,f 0,f 1,f 2,f 3,c]
 have hw:am G w:=by
  intro i
  fin_cases i<;> simp [w,habG,hbp,hpq,hqr,hrs,hsc',
   G.symm.symm a c hacG]
 have hwinj:Function.Injective w:=by
  intro i j hij
  fin_cases i<;> fin_cases j<;> simp [w] at hij ⊢<;> grind
 refine ⟨w,hw,hwinj,by simp [w],?_⟩
 simp [w,Sym2.eq_swap]
def m4 (H:SimpleGraph V) (b c:V):Prop:=
 ∃ p q:V,H.Adj b p/\H.Adj p q/\H.Adj q c
def nc (H:SimpleGraph V) (b c:V):Prop:=
 ∃ p q r:V,
  H.Adj b p/\H.Adj p q/\H.Adj q r/\H.Adj r c
def gr (H:SimpleGraph V) (b c:V):Prop:=
 ∃ p q r s:V,
  H.Adj b p/\H.Adj p q/\H.Adj q r/\H.Adj r s/\H.Adj s c
def bB (G H:SimpleGraph V):Prop:=
 (∀ x y (F:Finset V),x≠y->F.card<=3->m4 H x y->
  ∃ f:Fin 2->V,az G x y 1 f/\∀ i,f i∉F)/\
 (∀ x y (F:Finset V),x≠y->F.card<=3->nc H x y->
  ∃ f:Fin 3->V,az G x y 2 f/\∀ i,f i∉F)/\
 (∀ x y (F:Finset V),x≠y->F.card<=3->gr H x y->
  ∃ f:Fin 4->V,az G x y 3 f/\∀ i,f i∉F)
def dm (H:SimpleGraph V) (b c:V):Prop:=
 H.Adj b c\/m4 H b c\/gr H b c
omit [Fintype V] [DecidableEq V] in
theorem dm.nr (H:SimpleGraph V)
  {b c:V} (h:dm H b c):gr H b c:=by
 rcases h with h1 | h3 | h5
 ·exact ⟨c,b,c,b,h1,
   H.symm.symm b c h1,h1,H.symm.symm b c h1,h1⟩
 ·obtain ⟨p,q,hbp,hpq,hqc⟩:=h3
  exact ⟨p,b,p,q,hbp,
   H.symm.symm b p hbp,hbp,hpq,hqc⟩
 ·exact h5
omit [Fintype V] [DecidableEq V] in
theorem dE (H:SimpleGraph V)
  (v:Fin 7->V) (hv:am H v)
  (k:Fin 7) (hk:k≠0):
  dm H (v 0) (v k):=by
 have e01:H.Adj (v 0) (v 1):=by simpa using hv 0
 have e12:H.Adj (v 1) (v 2):=by simpa using hv 1
 have e23:H.Adj (v 2) (v 3):=by simpa using hv 2
 have e34:H.Adj (v 3) (v 4):=by simpa using hv 3
 have e45:H.Adj (v 4) (v 5):=by simpa using hv 4
 have e56:H.Adj (v 5) (v 6):=by simpa using hv 5
 have e60:H.Adj (v 6) (v 0):=by simpa using hv 6
 fin_cases k
 ·exact (hk rfl).elim
 ·exact Or.inl e01
 ·exact Or.inr<| Or.inr<|
   ⟨v 6,v 5,v 4,v 3,
    H.symm.symm _ _ e60,H.symm.symm _ _ e56,
    H.symm.symm _ _ e45,H.symm.symm _ _ e34,
    H.symm.symm _ _ e23⟩
 ·exact Or.inr<| Or.inl ⟨v 1,v 2,e01,e12,e23⟩
 ·exact Or.inr<| Or.inl
   ⟨v 6,v 5,H.symm.symm _ _ e60,
    H.symm.symm _ _ e56,H.symm.symm _ _ e45⟩
 ·exact Or.inr<| Or.inr
   ⟨v 1,v 2,v 3,v 4,e01,e12,e23,e34,e45⟩
 ·exact Or.inl (H.symm.symm _ _ e60)
def aQ (v:Fin 7->V) (i:Fin 7):Fin 7->V:=
 fun k=> v (i+k)
omit [Fintype V] [DecidableEq V] in
theorem dK (H:SimpleGraph V)
  (v:Fin 7->V) (hv:am H v) (i:Fin 7):
  am H (aQ v i):=by
 intro k
 simpa [aQ,add_assoc] using hv (i+k)
omit [Fintype V] [DecidableEq V] in
theorem gw (H:SimpleGraph V)
  (v:Fin 7->V) (hv:am H v)
  (i j:Fin 7) (hij:v i≠v j):
  dm H (v i) (v j):=by
 have hindex:i≠j:=by
  intro h
  exact hij (by rw [h])
 let k:Fin 7:=j-i
 have hk:k≠0:=by
  intro hz
  have hji:j=i:=sub_eq_zero.mp hz
  exact hindex hji.symm
 have hrot:=dE H
  (aQ v i) (dK H v hv i) k hk
 simpa [aQ,k,add_sub_cancel_left] using hrot
omit [Fintype V] [DecidableEq V] in
theorem de (H:SimpleGraph V)
  (v:Fin 7->V) (hv:am H v)
  (i j:Fin 7) (a b c:V)
  (he:s(v i,v (i+1))=s(a,b))
  (hf:s(v j,v (j+1))=s(a,c))
  (hbc:b≠c):gr H b c:=by
 have hb:∃ ib:Fin 7,v ib=b:=by
  rcases Sym2.eq_iff.mp he with h | h
  ·exact ⟨i+1,h.2⟩
  ·exact ⟨i,h.1⟩
 have hc:∃ jc:Fin 7,v jc=c:=by
  rcases Sym2.eq_iff.mp hf with h | h
  ·exact ⟨j+1,h.2⟩
  ·exact ⟨j,h.1⟩
 obtain ⟨ib,hib⟩:=hb
 obtain ⟨jc,hjc⟩:=hc
 have hneq:v ib≠v jc:=by simpa [hib,hjc] using hbc
 have hodd:=gw H v hv ib jc hneq
 simpa [hib,hjc] using hodd.nr H
omit [Fintype V] in
theorem cH
  (G H:SimpleGraph V) (hHG:H<=G)
  (hRobust:bB G H)
  (v:Fin 7->V) (hv:am H v)
  (h02:v 0≠v 2) (h03:v 0≠v 3) (h13:v 1≠v 3):
  ∃ (w:Fin 7->V) (_hw:am G w),
   Function.Injective w/\∃ p q:Fin 7,
    s(w p,w (p+1))=s(v 0,v (0+1))/\
    s(w q,w (q+1))=s(v 2,v (2+1)):=by
 have h34:H.Adj (v 3) (v 4):=by simpa using hv 3
 have h45:H.Adj (v 4) (v 5):=by simpa using hv 4
 have h56:H.Adj (v 5) (v 6):=by simpa using hv 5
 have h60:H.Adj (v 6) (v 0):=by simpa using hv 6
 have hFour:nc H (v 3) (v 0):=
  ⟨v 4,v 5,v 6,h34,h45,h56,h60⟩
 obtain ⟨f,hf,havoid⟩:=hRobust.2.1
  (v 3) (v 0) ({v 1,v 2}:Finset V) h03.symm
  (Finset.card_le_two.trans (by decide)) hFour
 have h01:H.Adj (v 0) (v 1):=by simpa using hv 0
 have h12:H.Adj (v 1) (v 2):=by simpa using hv 1
 have h23:H.Adj (v 2) (v 3):=by simpa using hv 2
 obtain ⟨w,hw,hinj,he,hf'⟩:=
  dM G H hHG
   (v 0) (v 1) (v 2) (v 3)
   h01 h12 h23 h02 h03 h13 f hf havoid
 exact ⟨w,hw,hinj,0,2,by simpa using he,by simpa using hf'⟩
omit [Fintype V] in
theorem cx
  (G H:SimpleGraph V) (hHG:H<=G)
  (hRobust:bB G H)
  (v:Fin 7->V) (hv:am H v)
  (h03:v 0≠v 3) (h04:v 0≠v 4)
  (h13:v 1≠v 3) (h14:v 1≠v 4):
  ∃ (w:Fin 7->V) (_hw:am G w),
   Function.Injective w/\∃ p q:Fin 7,
    s(w p,w (p+1))=s(v 0,v (0+1))/\
    s(w q,w (q+1))=s(v 3,v (3+1)):=by
 have h34:H.Adj (v 3) (v 4):=by simpa using hv 3
 have h45:H.Adj (v 4) (v 5):=by simpa using hv 4
 have h56:H.Adj (v 5) (v 6):=by simpa using hv 5
 have h60:H.Adj (v 6) (v 0):=by simpa using hv 6
 have h01:H.Adj (v 0) (v 1):=by simpa using hv 0
 have hnormal:v 2≠v 0->v 2≠v 4->
   ∃ f:Fin 2->V,
    az G (v 4) (v 0) 1 f/\
    ∀ i,f i∉({v 1,v 2,v 3}:Finset V):=by
  intro _ _
  exact hRobust.1 (v 4) (v 0) ({v 1,v 2,v 3}:Finset V)
   h04.symm Finset.card_le_three ⟨v 5,v 6,h45,h56,h60⟩
 have ha:v 2=v 0->
   ∃ f:Fin 3->V,
    az G (v 4) (v 1) 2 f/\
    ∀ i,f i∉({v 0,v 3}:Finset V):=by
  intro _
  exact hRobust.2.1 (v 4) (v 1) ({v 0,v 3}:Finset V)
   h14.symm (Finset.card_le_two.trans (by decide))
    ⟨v 5,v 6,v 0,h45,h56,h60,h01⟩
 have hd:v 2=v 4->
   ∃ f:Fin 3->V,
    az G (v 3) (v 0) 2 f/\
    ∀ i,f i∉({v 1,v 4}:Finset V):=by
  intro _
  exact hRobust.2.1 (v 3) (v 0) ({v 1,v 4}:Finset V)
   h03.symm (Finset.card_le_two.trans (by decide))
    ⟨v 4,v 5,v 6,h34,h45,h56,h60⟩
 exact eE G H hHG v hv
  h03 h04 h13 h14 hnormal ha hd
omit [Fintype V] [DecidableEq V] in
theorem bs
  (G H:SimpleGraph V) (hHG:H<=G)
  (hRobust:bB G H)
  (v:Fin 7->V) (hv:am H v)
  (i j:Fin 7) (a b c:V)
  (he:s(v i,v (i+1))=s(a,b))
  (hf:s(v j,v (j+1))=s(a,c))
  (hbc:b≠c):
  ∃ (w:Fin 7->V) (_hw:am G w),
   Function.Injective w/\∃ p q:Fin 7,
    s(w p,w (p+1))=s(v i,v (i+1))/\
    s(w q,w (q+1))=s(v j,v (j+1)):=by
 have hab:H.Adj a b:=by
  change s(a,b)∈H.edgeSet
  rw [←he]
  exact hv i
 have hac:H.Adj a c:=by
  change s(a,c)∈H.edgeSet
  rw [←hf]
  exact hv j
 have hfive:=de H v hv i j a b c he hf hbc
 obtain ⟨f,hfpath,havoid⟩:=hRobust.2.2 b c ({a}:Finset V)
  hbc (by simp) hfive
 obtain ⟨w,hw,hinj,hwe,hwf⟩:=
  jH G H hHG a b c hab hac hbc f hfpath
   (fun k hk=> havoid k (by simpa using hk))
 exact ⟨w,hw,hinj,0,6,hwe.trans he.symm,hwf.trans hf.symm⟩
omit [Fintype V] [DecidableEq V] in
theorem fQ
  (G H:SimpleGraph V) (hHG:H<=G)
  (hRobust:bB G H)
  (v:Fin 7->V) (hv:am H v)
  (i j:Fin 7)
  (hdistinct:s(v i,v (i+1))≠s(v j,v (j+1)))
  (hshare:v i=v j\/v i=v (j+1)\/
   v (i+1)=v j\/v (i+1)=v (j+1)):
  ∃ (w:Fin 7->V) (_hw:am G w),
   Function.Injective w/\∃ p q:Fin 7,
    s(w p,w (p+1))=s(v i,v (i+1))/\
    s(w q,w (q+1))=s(v j,v (j+1)):=by
 rcases hshare with h | h | h | h
 ·have hbc:v (i+1)≠v (j+1):=by
   intro heq
   exact hdistinct (by simp [h,heq])
  exact bs G H hHG hRobust
   v hv i j (v i) (v (i+1)) (v (j+1)) rfl
   (by simp [h]) hbc
 ·have hbc:v (i+1)≠v j:=by
   intro heq
   exact hdistinct (by simp [h,heq,Sym2.eq_swap])
  exact bs G H hHG hRobust
   v hv i j (v i) (v (i+1)) (v j) rfl
   (by simp [h,Sym2.eq_swap]) hbc
 ·have hbc:v i≠v (j+1):=by
   intro heq
   exact hdistinct (by simp [h,heq,Sym2.eq_swap])
  exact bs G H hHG hRobust
   v hv i j (v (i+1)) (v i) (v (j+1))
   (by simp [Sym2.eq_swap]) (by simp [h]) hbc
 ·have hbc:v i≠v j:=by
   intro heq
   exact hdistinct (by simp [h,heq])
  exact bs G H hHG hRobust
   v hv i j (v (i+1)) (v i) (v j)
   (by simp [Sym2.eq_swap]) (by simp [h,Sym2.eq_swap]) hbc
omit [Fintype V] in
theorem f4
  (G H:SimpleGraph V) (hHG:H<=G)
  (hRobust:bB G H)
  (v:Fin 7->V) (hv:am H v) (k:Fin 7)
  (h00:v 0≠v k) (h01:v 0≠v (k+1))
  (h10:v 1≠v k) (h11:v 1≠v (k+1)):
  ∃ (w:Fin 7->V) (_hw:am G w),
   Function.Injective w/\∃ p q:Fin 7,
    s(w p,w (p+1))=s(v 0,v (0+1))/\
    s(w q,w (q+1))=s(v k,v (k+1)):=by
 fin_cases k
 ·exact (h00 rfl).elim
 ·simp at h10
 ·exact cH G H hHG hRobust
   v hv h00 h01 h11
 ·exact cx G H hHG hRobust
   v hv h00 h01 h10 h11
 ·let u:=aQ v 4
  have hu:am H u:=dK H v hv 4
  obtain ⟨w,hw,hinj,p,q,hp,hq⟩:=
   cx G H hHG hRobust
    u hu
    (by simpa [u,aQ] using h00.symm)
    (by simpa [u,aQ] using h10.symm)
    (by simpa [u,aQ] using h01.symm)
    (by simpa [u,aQ] using h11.symm)
  refine ⟨w,hw,hinj,q,p,?_,?_⟩
  ·simpa [u,aQ] using hq
  ·simpa [u,aQ] using hp
 ·let u:=aQ v 5
  have hu:am H u:=dK H v hv 5
  obtain ⟨w,hw,hinj,p,q,hp,hq⟩:=
   cH G H hHG hRobust
    u hu
    (by simpa [u,aQ] using h00.symm)
    (by simpa [u,aQ] using h10.symm)
    (by simpa [u,aQ] using h11.symm)
  refine ⟨w,hw,hinj,q,p,?_,?_⟩
  ·simpa [u,aQ] using hq
  ·simpa [u,aQ] using hp
 ·simp at h01
omit [Fintype V] in
theorem gH
  (G H:SimpleGraph V) (hHG:H<=G)
  (hRobust:bB G H):
  bl G H:=by
 intro v hv i j hdistinct
 by_cases hshare:v i=v j\/v i=v (j+1)\/
   v (i+1)=v j\/v (i+1)=v (j+1)
 ·exact fQ G H hHG hRobust
   v hv i j hdistinct hshare
 have h00:v i≠v j:=fun h=> hshare (Or.inl h)
 have h01:v i≠v (j+1):=fun h=> hshare (Or.inr (Or.inl h))
 have h10:v (i+1)≠v j:=
  fun h=> hshare (Or.inr (Or.inr (Or.inl h)))
 have h11:v (i+1)≠v (j+1):=
  fun h=> hshare (Or.inr (Or.inr (Or.inr h)))
 let u:=aQ v i
 let k:Fin 7:=j-i
 have hu:am H u:=dK H v hv i
 have hidx:i+(j-i+1)=j+1:=by
  rw [←add_assoc]
  simp
 have hu00:u 0≠u k:=by
  simpa [u,aQ,k,add_sub_cancel_left] using h00
 have hu01:u 0≠u (k+1):=by
  simpa [u,aQ,k,hidx] using h01
 have hu10:u 1≠u k:=by
  simpa [u,aQ,k,add_sub_cancel_left] using h10
 have hu11:u 1≠u (k+1):=by
  simpa [u,aQ,k,hidx] using h11
 obtain ⟨w,hw,hinj,p,q,hp,hq⟩:=
  f4 G H hHG hRobust
   u hu k hu00 hu01 hu10 hu11
 refine ⟨w,hw,hinj,p,q,?_,?_⟩
 ·simpa [u,aQ] using hp
 ·simpa [u,aQ,k,hidx] using hq
end Erdos809
namespace Erdos809
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
 (G:SimpleGraph V) [DecidableRel G.Adj]
def d8 (ε d:ℝ) (L Q:ℕ):Prop:=
 (14:ℝ)*(2*(L:ℝ))< (d-ε)^3*Q/\
 (24:ℝ)*(2*(L:ℝ))^2<
  ((1-2*ε)*(d-ε)^4)*Q/\
 (36:ℝ)*(2*(L:ℝ))^3<
  ((d-ε)^5*(1-ε)^2)*Q
theorem js
  (ε d:ℝ) (L:ℕ)
  (hε:0< ε) (hd:2*ε<=d) (hεquarter:ε<=1/4):
  ∃ Q:ℕ,2<=Q/\d8 ε d L Q:=by
 have hdpos:0< d-ε:=by linarith
 have hfour:0< 1-2*ε:=by linarith
 have hfive:0< 1-ε:=by linarith
 let c3:ℝ:=(d-ε)^3
 let c4:ℝ:=(1-2*ε)*(d-ε)^4
 let c5:ℝ:=(d-ε)^5*(1-ε)^2
 let a3:ℝ:=14*(2*(L:ℝ))
 let a4:ℝ:=24*(2*(L:ℝ))^2
 let a5:ℝ:=36*(2*(L:ℝ))^3
 have hc3:0< c3:=pow_pos hdpos _
 have hc4:0< c4:=mul_pos hfour (pow_pos hdpos _)
 have hc5:0< c5:=mul_pos (pow_pos hdpos _) (pow_pos hfive _)
 obtain ⟨q3,hq3⟩:=exists_nat_gt (a3/c3)
 obtain ⟨q4,hq4⟩:=exists_nat_gt (a4/c4)
 obtain ⟨q5,hq5⟩:=exists_nat_gt (a5/c5)
 let Q:=max 2 (max q3 (max q4 q5))
 have hQ:2<=Q:=le_max_left _ _
 have hq3Q:(q3:ℝ)<=Q:=by
  exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _))
 have hq4Q:(q4:ℝ)<=Q:=by
  exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
   (le_max_right _ _)))
 have hq5Q:(q5:ℝ)<=Q:=by
  exact_mod_cast (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
   (le_max_right _ _)))
 have h3:a3< c3*Q:=by
  simpa [mul_comm] using (div_lt_iff₀ hc3).mp (hq3.trans_le hq3Q)
 have h4:a4< c4*Q:=by
  simpa [mul_comm] using (div_lt_iff₀ hc4).mp (hq4.trans_le hq4Q)
 have h5:a5< c5*Q:=by
  simpa [mul_comm] using (div_lt_iff₀ hc5).mp (hq5.trans_le hq5Q)
 exact ⟨Q,hQ,h3,h4,h5⟩
theorem fJ
  (P:Finpartition (univ:Finset V)) (ε d:ℝ) (L Q:ℕ)
  (hε:0< ε) (hd:2*ε<=d) (hεhalf:ε<=1/2)
  (hP:P.IsEquipartition) (hL:0< L) (hQ:2<=Q)
  (hPL:P.parts.card<=L)
  (hn:Q*L<=Fintype.card V)
  (hmargins:d8 ε d L Q):
  bB G (ak G P ε d):=by
 have hdpos:0< d-ε:=by linarith
 have hcoef4:0< 1-2*ε:=by
  have hmargin4:=hmargins.2.1
  by_contra h
  have hnonpos:1-2*ε<=0:=le_of_not_gt h
  have hright:((1-2*ε)*(d-ε)^4)*(Q:ℝ)<=0:=by
   have hq:(0:ℝ)<=Q:=Nat.cast_nonneg _
   have hp:0<=(d-ε)^4:=pow_nonneg hdpos.le _
   exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hnonpos hp) hq
  have hleft:(0:ℝ)<=24*(2*(L:ℝ))^2:=by positivity
  linarith
 have hcoef5:0< 1-ε:=by linarith
 have hc3:0< (d-ε)^3:=pow_pos hdpos _
 have hc4:0< (1-2*ε)*(d-ε)^4:=
  mul_pos hcoef4 (pow_pos hdpos _)
 have hc5:0< (d-ε)^5*(1-ε)^2:=
  mul_pos (pow_pos hdpos _) (pow_pos hcoef5 _)
 have hlarge:2*L<=Fintype.card V:=
  (Nat.mul_le_mul_right L hQ).trans hn
 let m:=Fintype.card V/P.parts.card
 have hmin (x:V):m<=(P.part x).card:=
  (c2 P L hP hL hPL hlarge
   (P.part x) (P.part_mem.mpr (Finset.mem_univ x))).1
 have hbig3:(14:ℝ)*Fintype.card V<
   (d-ε)^3*(m:ℝ)^2:=by
  simpa [m] using b0 P
   L Q 1 14 ((d-ε)^3) hP hL hQ hPL hn hc3
    (by simpa using hmargins.1)
 have hbig4:(24:ℝ)*(Fintype.card V:ℝ)^2<
   (1-2*ε)*(d-ε)^4*(m:ℝ)^3:=by
  simpa [m] using b0 P
   L Q 2 24 ((1-2*ε)*(d-ε)^4)
   hP hL hQ hPL hn hc4 hmargins.2.1
 have hbig5:(36:ℝ)*(Fintype.card V:ℝ)^3<
   (d-ε)^5*(1-ε)^2*(m:ℝ)^4:=by
  simpa [m] using b0 P
   L Q 3 36 ((d-ε)^5*(1-ε)^2)
   hP hL hQ hPL hn hc5 hmargins.2.2
 constructor
 ·intro x y F hxy hF hwalk
  obtain ⟨p,q,hxp,hpq,hqy⟩:=hwalk
  exact fD G P m hε hd hmin hbig3
   x p q y hxp hpq hqy hxy F hF
 constructor
 ·intro x y F hxy hF hwalk
  obtain ⟨p,q,r,hxp,hpq,hqr,hry⟩:=hwalk
  exact fO G P m hε hd
   hεhalf hmin hbig4 x p q r y hxp hpq hqr hry hxy F hF
 ·intro x y F hxy hF hwalk
  obtain ⟨p,q,r,s,hxp,hpq,hqr,hrs,hsy⟩:=hwalk
  exact fP G P m hε hd
   hεhalf hmin hbig5 x p q r s y hxp hpq hqr hrs hsy hxy F hF
theorem fI
  (P:Finpartition (univ:Finset V)) (ε d:ℝ) (L Q:ℕ)
  (hε:0< ε) (hd:2*ε<=d) (hεhalf:ε<=1/2)
  (hP:P.IsEquipartition) (hL:0< L) (hQ:2<=Q)
  (hPL:P.parts.card<=L)
  (hn:Q*L<=Fintype.card V)
  (hmargins:d8 ε d L Q):
  bl G (ak G P ε d):=
 gH G _
  (g1 G P ε d)
  (fJ G P ε d L Q
   hε hd hεhalf hP hL hQ hPL hn hmargins)
open scoped Classical
theorem jt [Nonempty V]
  (ε d τ:ℝ) (l Q:ℕ)
  (hε:0< ε) (hd:2*ε<=d) (hεhalf:ε<=1/2)
  (hτ:0< τ) (hbase:4/τ<=(l:ℝ))
  (hQ:2<=Q)
  (hmargins:d8 ε d
   (SzemerediRegularity.bound ε l) Q)
  (hn:Q*SzemerediRegularity.bound ε l<=Fintype.card V):
  ∃ H:SimpleGraph V,
   H<=G/\bl G H/\
   2*((G.edgeFinset.card:ℝ)-H.edgeFinset.card)<
    (6*ε+τ/2+4*d)*(Fintype.card V:ℝ)^2:=by
 let L:=SzemerediRegularity.bound ε l
 have hL:0< L:=SzemerediRegularity.bound_pos ε l
 have hl:l<=Fintype.card V:=by
  have hbound:l<=L:=SzemerediRegularity.le_bound ε l
  have hLQ:L<=Q*L:=by
   calc
    L=1*L:=by simp
    _<=Q*L:=Nat.mul_le_mul_right L (by omega)
  exact hbound.trans (hLQ.trans hn)
 obtain ⟨P,hP,hPl,hPL,hPε,hdeletion⟩:=
  ek G ε d τ l
   hε hd hτ hl hbase
 refine ⟨ak G P ε d,
  g1 G P ε d,?_,hdeletion⟩
 exact fI G P ε d L Q
  hε hd hεhalf hP hL hQ hPL hn hmargins
theorem il
  (ε d τ:ℝ) (l:ℕ)
  (hε:0< ε) (hd:2*ε<=d) (hεquarter:ε<=1/4)
  (hτ:0< τ) (hbase:4/τ<=(l:ℝ)):
  ∃ N:ℕ,∀ n:ℕ,N<=n->
   ∀ G:SimpleGraph (Fin n),
    ∃ H:SimpleGraph (Fin n),
     H<=G/\bl G H/\
     2*((G.edgeFinset.card:ℝ)-H.edgeFinset.card)<
      (6*ε+τ/2+4*d)*(n:ℝ)^2:=by
 let L:=SzemerediRegularity.bound ε l
 obtain ⟨Q,hQ,hmargins⟩:=
  js ε d L hε hd hεquarter
 refine ⟨Q*L,?_⟩
 intro n hn G
 have hL:0< L:=SzemerediRegularity.bound_pos ε l
 have hN:0< Q*L:=Nat.mul_pos (by omega) hL
 have hn0:0< n:=lt_of_lt_of_le hN hn
 have:Nonempty (Fin n):=⟨⟨0,hn0⟩⟩
 have hn':Q*SzemerediRegularity.bound ε l<=Fintype.card (Fin n):=by
  simpa [L] using hn
 simpa [Fintype.card_fin] using
  jt G ε d τ l Q hε hd (by linarith)
   hτ hbase hQ hmargins hn'
theorem cn
  (η:ℝ) (hη:0< η):
  ∃ N:ℕ,∀ n:ℕ,N<=n->
   ∀ G:SimpleGraph (Fin n),
    ∃ H:SimpleGraph (Fin n),
     H<=G/\bl G H/\
     (G.edgeFinset.card:ℝ)-H.edgeFinset.card<
      η*(n:ℝ)^2:=by
 let δ:ℝ:=min (η/100) (1/8)
 have hδ:0< δ:=lt_min (div_pos hη (by norm_num)) (by norm_num)
 have hδsmall:δ<=η/100:=min_le_left _ _
 have hδquarter:δ<=1/4:=
  (min_le_right _ _).trans (by norm_num)
 obtain ⟨l,hl⟩:=exists_nat_gt (4/δ)
 have hbase:4/δ<=(l:ℝ):=hl.le
 obtain ⟨N,hN⟩:=
  il δ (2*δ) δ l
   hδ (le_refl _) hδquarter hδ hbase
 refine ⟨N,?_⟩
 intro n hn G
 obtain ⟨H,hHG,hLift,hLoss⟩:=hN n hn G
 refine ⟨H,hHG,hLift,?_⟩
 have hcost:6*δ+δ/2+4*(2*δ)<=2*η:=by
  linarith
 have hsq:(0:ℝ)<=(n:ℝ)^2:=sq_nonneg _
 have hmul:=mul_le_mul_of_nonneg_right hcost hsq
 nlinarith
end Erdos809
namespace Erdos809
open Finset
theorem fW {ι:Type*} [Fintype ι]
  (p x:ι->ℝ) (hp:∑ i,p i=1):
  (∑ i,p i*(x i-∑ j,p j*x j)^2)=
   (∑ i,p i*x i^2)-(∑ i,p i*x i)^2:=by
 let μ:=∑ i,p i*x i
 change (∑ i,p i*(x i-μ)^2)=
  (∑ i,p i*x i^2)-μ^2
 calc
  (∑ i,p i*(x i-μ)^2)=
    ∑ i,(p i*x i^2-(2*μ)*(p i*x i)+μ^2*p i):=by
   apply sum_congr rfl
   intro i _
   ring
  _=(∑ i,p i*x i^2)-(2*μ)*(∑ i,p i*x i)+
     μ^2*(∑ i,p i):=by
   simp only [sum_add_distrib,sum_sub_distrib,←mul_sum]
  _=(∑ i,p i*x i^2)-μ^2:=by
   rw [hp]
   dsimp [μ]
   ring
theorem jJ {ι:Type*} [Fintype ι]
  (p x y:ι->ℝ) (hp0:∀ i,0<=p i)
  (hp1:∑ i,p i=1)
  (hxy:∀ i,0<=y i/\y i<=x i/\x i<=1)
  (δ:ℝ) (hδ:∑ i,p i*(x i-y i)<=δ):
  |(∑ i,p i*(x i-∑ j,p j*x j)^2)-
   (∑ i,p i*(y i-∑ j,p j*y j)^2)|<=2*δ:=by
 let μx:=∑ i,p i*x i
 let μy:=∑ i,p i*y i
 let S:=∑ i,p i*(x i^2-y i^2)
 have hμx0:0<=μx:=by
  dsimp [μx]
  apply sum_nonneg
  intro i _
  exact mul_nonneg (hp0 i) (le_trans (hxy i).1 (hxy i).2.1)
 have hμy0:0<=μy:=by
  dsimp [μy]
  apply sum_nonneg
  intro i _
  exact mul_nonneg (hp0 i) (hxy i).1
 have hμx1:μx<=1:=by
  calc
   μx<=∑ i,p i:=by
    dsimp [μx]
    apply sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (hp0 i) (hxy i).2.2
   _=1:=hp1
 have hμy1:μy<=1:=le_trans (by
  dsimp [μy,μx]
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hxy i).2.1 (hp0 i)) hμx1
 have hμdiff:μx-μy=∑ i,p i*(x i-y i):=by
  dsimp [μx,μy]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring
 have hμdiff0:0<=μx-μy:=by
  rw [hμdiff]
  apply sum_nonneg
  intro i _
  exact mul_nonneg (hp0 i) (sub_nonneg.mpr (hxy i).2.1)
 have hμdiffδ:μx-μy<=δ:=by simpa [hμdiff] using hδ
 have hM0:0<=μx^2-μy^2:=by nlinarith [hμdiff0,hμx0,hμy0]
 have hMle:μx^2-μy^2<=2*δ:=by
  have hsum:μx+μy<=2:=by linarith
  nlinarith [mul_nonneg hμdiff0 (sub_nonneg.mpr hsum)]
 have hS0:0<=S:=by
  dsimp [S]
  apply sum_nonneg
  intro i _
  have hsq:0<=x i^2-y i^2:=by
   nlinarith [mul_nonneg (sub_nonneg.mpr (hxy i).2.1)
    (add_nonneg (le_trans (hxy i).1 (hxy i).2.1) (hxy i).1)]
  exact mul_nonneg (hp0 i) hsq
 have hSle:S<=2*δ:=by
  calc
   S<=∑ i,p i*(2*(x i-y i)):=by
    dsimp [S]
    apply sum_le_sum
    intro i _
    have hxi:=(hxy i).2.2
    have hyi:=(hxy i).2.1
    have hy0:=(hxy i).1
    have hsq:x i^2-y i^2<=2*(x i-y i):=by
     nlinarith [mul_nonneg (sub_nonneg.mpr hyi)
      (by linarith:0<=2-(x i+y i))]
    exact mul_le_mul_of_nonneg_left hsq (hp0 i)
   _=2*(∑ i,p i*(x i-y i)):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
   _<=2*δ:=by linarith
 have hV:
   (∑ i,p i*(x i-∑ j,p j*x j)^2)-
    (∑ i,p i*(y i-∑ j,p j*y j)^2)=
     S-(μx^2-μy^2):=by
  rw [fW p x hp1,
   fW p y hp1]
  have hmoment:
    (∑ i,p i*x i^2)-(∑ i,p i*y i^2)=
     ∑ i,p i*(x i^2-y i^2):=by
   rw [←sum_sub_distrib]
   apply sum_congr rfl
   intro i _
   ring
  rw [show
   (∑ i,p i*x i^2)-(∑ i,p i*x i)^2-
    ((∑ i,p i*y i^2)-(∑ i,p i*y i)^2)=
     ((∑ i,p i*x i^2)-(∑ i,p i*y i^2))-
      ((∑ i,p i*x i)^2-(∑ i,p i*y i)^2) by ring]
  rw [hmoment]
 rw [hV]
 exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem eJ {n:ℕ}
  (hn:0< n) (G H:SimpleGraph (Fin n)) (hHG:H<=G)
  (η:ℝ)
  (hloss:ah G.Adj (ae n)-
   ah H.Adj (ae n)<=η):
  |ax (al G) (ae n)-
   ax (al H) (ae n)|<=4*η:=by
 let p:=ae n
 let x:=degree (al G) p
 let y:=degree (al H) p
 have hp0:∀ i:Fin n,0<=p i:=fun i=>
  le_of_lt (ck hn i)
 have hp1:∑ i:Fin n,p i=1:=e8 hn
 have hAmon (i j:Fin n):
   al H i j<=al G i j:=by
  classical
  by_cases hij:H.Adj i j
  ·have hGij:G.Adj i j:=hHG hij
   simp [al,a9,hij,hGij]
  ·by_cases hGij:G.Adj i j<;>
    simp [al,a9,hij,hGij]
 have hxy (i:Fin n):0<=y i/\y i<=x i/\x i<=1:=by
  refine ⟨?_,?_,?_⟩
  ·dsimp [y,degree]
   apply sum_nonneg
   intro j _
   exact mul_nonneg (fy H i j) (hp0 j)
  ·dsimp [x,y,degree]
   apply sum_le_sum
   intro j _
   exact mul_le_mul_of_nonneg_right (hAmon i j) (hp0 j)
  ·calc
    x i<=∑ j:Fin n,p j:=by
     dsimp [x,degree]
     apply sum_le_sum
     intro j _
     exact mul_le_of_le_one_left (hp0 j)
      (fz G i j)
    _=1:=hp1
 have hmean (X:SimpleGraph (Fin n)):
   bi (al X) p=2*ah X.Adj p:=by
  unfold bi ah
  simp_rw [←cJ]
  change (∑ i:Fin n,p i*degree (al X) p i)=
   2*((1/2:ℝ)*
    ∑ i:Fin n,p i*degree (al X) p i)
  ring
 have hδ:(∑ i:Fin n,p i*(x i-y i))<=2*η:=by
  have hsum:(∑ i:Fin n,p i*(x i-y i))=
    bi (al G) p-
     bi (al H) p:=by
   dsimp [x,y,bi]
   rw [←sum_sub_distrib]
   apply sum_congr rfl
   intro i _
   ring
  rw [hsum,hmean G,hmean H]
  linarith
 have hstable:=jJ p x y hp0 hp1 hxy
  (2*η) hδ
 have hbound:(2:ℝ)*(2*η)=4*η:=by ring
 rw [hbound] at hstable
 simpa only [ax,bi,p,x,y,mul_comm] using hstable
theorem cS {n:ℕ}
  (hn:0< n) (G H:SimpleGraph (Fin n)) (hHG:H<=G)
  (η:ℝ)
  (hcount:(Nat.card G.edgeSet:ℝ)-
   (Nat.card H.edgeSet:ℝ)<=η*(n:ℝ)^2):
  |ax (al G) (ae n)-
   ax (al H) (ae n)|<=4*η:=by
 apply eJ hn G H hHG η
 rw [bf G hn,
  bf H hn]
 have hnreal:0< (n:ℝ):=Nat.cast_pos.mpr hn
 have hnpow:0< (n:ℝ)^2:=pow_pos hnreal _
 have hrewrite:
   (Nat.card G.edgeSet:ℝ)/(n:ℝ)^2-
    (Nat.card H.edgeSet:ℝ)/(n:ℝ)^2=
     ((Nat.card G.edgeSet:ℝ)-(Nat.card H.edgeSet:ℝ))/
      (n:ℝ)^2:=by ring
 rw [hrewrite]
 exact (div_le_iff₀ hnpow).2 hcount
end Erdos809
namespace Erdos809
end Erdos809
namespace Erdos809
theorem cI
  (colors:ℕ->ℕ)
  (G:(n:ℕ)->SimpleGraph (Fin n))
  (C:(n:ℕ)->(G n).EdgeLabeling (Fin (colors n)))
  (φ:ℕ->ℕ) (hφ:StrictMono φ)
  (v₀:ℝ) (hv₀:0< v₀)
  (hcard:∀ᶠ j:ℕ in Filter.atTop,
   Nat.card (G (φ j)).edgeSet=φ j*φ j/4+1)
  (hRainbow:∀ᶠ j:ℕ in Filter.atTop,
   ab 7 (G (φ j)) (C (φ j)))
  (hvariance:∀ᶠ j:ℕ in Filter.atTop,
   v₀<=ax (al (G (φ j)))
    (ae (φ j))):
  ∀ ε:ℝ,0< ε->∀ᶠ j:ℕ in Filter.atTop,
   (1/8:ℝ)-ε<=
    (colors (φ j):ℝ)/(φ j:ℝ)^2:=by
 classical
 intro ε hε
 obtain ⟨γ,hγpos,hγlt,hcoeffpos,hmargin⟩:=
  ch ε hε
 let v:ℝ:=v₀/2
 let η:ℝ:=min ((γ-γ^2/2)*v/2) (v₀/8)
 have hv:0< v:=half_pos hv₀
 have hηpos:0< η:=by
  dsimp [η]
  exact lt_min (half_pos (mul_pos hcoeffpos hv)) (by linarith)
 have hηle:η<=v₀/8:=min_le_right _ _
 have hgain:η< (γ-γ^2/2)*v:=by
  have hcv:0< (γ-γ^2/2)*v:=mul_pos hcoeffpos hv
  have hηhalf:η<=(γ-γ^2/2)*v/2:=min_le_left _ _
  linarith
 obtain ⟨N,hN⟩:=cn η hηpos
 have hNφ:∀ᶠ j:ℕ in Filter.atTop,N<=φ j:=
  hφ.tendsto_atTop.eventually (Filter.eventually_ge_atTop N)
 have h1φ:∀ᶠ j:ℕ in Filter.atTop,1<=φ j:=
  hφ.tendsto_atTop.eventually (Filter.eventually_ge_atTop 1)
 filter_upwards [hcard,hRainbow,hvariance,hNφ,h1φ] with
  j hc hrain hV hnN hn1
 have hnpos:0< φ j:=by omega
 obtain ⟨H,hsub,hlift,hLoss⟩:=hN (φ j) hnN (G (φ j))
 have hGcard:(Nat.card (G (φ j)).edgeSet:ℝ)=
   ((G (φ j)).edgeFinset.card:ℝ):=by
  rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
 have hHcard:(Nat.card H.edgeSet:ℝ)=
   (H.edgeFinset.card:ℝ):=by
  rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
 have hcount:(Nat.card (G (φ j)).edgeSet:ℝ)-
   (Nat.card H.edgeSet:ℝ)<=η*(φ j:ℝ)^2:=by
  rw [hGcard,hHcard]
  exact le_of_lt hLoss
 have hstable:=cS hnpos
  (G (φ j)) H hsub η hcount
 have hdiff:=(abs_le.mp hstable).2
 have hvarH:v<=ax (al H)
   (ae (φ j)):=by
  dsimp [v]
  linarith
 have hbase:(1/4:ℝ)<=
   ah (G (φ j)).Adj (ae (φ j)):=
  le_of_lt (bq hnpos
   (G (φ j)) hc)
 have hdelmass:=bI hnpos
  (G (φ j)) H η hcount
 have hfinite:=bM hnpos
  (G (φ j)) H (C (φ j)) hsub hrain hlift γ η v hγpos hγlt
  hbase hdelmass hvarH hgain
 exact le_of_lt (cj (φ j)
  (colors (φ j)) ε γ hnpos hmargin hfinite)
end Erdos809
namespace Erdos809.NearRegularExtraction
noncomputable section
open Classical Finset
def aE {n:ℕ} (G:SimpleGraph (Fin n)) (cutoff:ℕ):
  Finset (Fin n):=
 Finset.univ.filter (fun v=> G.degree v< cutoff)
def a8 {n:ℕ} (G:SimpleGraph (Fin n)) (cutoff:ℕ):
  Finset (Fin n):=
 Finset.univ \ aE G cutoff
def degreeDeviationEnergy {n:ℕ} (G:SimpleGraph (Fin n)) (μ:ℝ):ℝ:=
 ∑ v:Fin n,((G.degree v:ℝ)-μ)^2
def ex {n:ℕ} (G:SimpleGraph (Fin n)):ℝ:=
 2*(G.edgeFinset.card:ℝ)/(n:ℝ)
def graphDegreeVariance {n:ℕ} (G:SimpleGraph (Fin n)):ℝ:=
 degreeDeviationEnergy G (ex G)/(n:ℝ)^3
theorem ja {n:ℕ}
  (G:SimpleGraph (Fin n)) (hn:0< n)
  (hdense:n*n<=4*G.edgeFinset.card):
  (n:ℝ)/2<=ex G:=by
 have hnreal:(0:ℝ)< n:=by exact_mod_cast hn
 have hdenseR:(n:ℝ)*n<=4*(G.edgeFinset.card:ℝ):=by
  exact_mod_cast hdense
 unfold ex
 apply (le_div_iff₀ hnreal).2
 nlinarith
theorem i8 {n:ℕ}
  (G:SimpleGraph (Fin n)) (cutoff:ℕ) (μ gap:ℝ)
  (hgap:0<=gap) (hcenter:(cutoff:ℝ)+gap<=μ):
  (aE G cutoff).card*gap^2<=
   degreeDeviationEnergy G μ:=by
 let L:=aE G cutoff
 have hpoint (v:Fin n) (hv:v∈L):
   gap^2<=((G.degree v:ℝ)-μ)^2:=by
  have hlow:G.degree v< cutoff:=by
   simpa [L,aE] using hv
  have hlowR:(G.degree v:ℝ)< cutoff:=by exact_mod_cast hlow
  have hdiff:gap<=μ-(G.degree v:ℝ):=by linarith
  have hnonneg:0<=μ-(G.degree v:ℝ):=by linarith
  have hprod:=mul_nonneg (sub_nonneg.mpr hdiff)
   (add_nonneg hnonneg hgap)
  nlinarith
 have hsum:(L.card:ℝ)*gap^2<=
   ∑ v∈L,((G.degree v:ℝ)-μ)^2:=by
  simpa using Finset.sum_le_sum (s:=L) hpoint
 have hsubset:(∑ v∈L,((G.degree v:ℝ)-μ)^2)<=
   ∑ v:Fin n,((G.degree v:ℝ)-μ)^2:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
  intro v hv hnot
  positivity
 exact hsum.trans hsubset
theorem cN {n:ℕ}
  (G:SimpleGraph (Fin n)) (hn:0< n)
  (hdense:n*n<=4*G.edgeFinset.card)
  (cutoff:ℕ) (gap:ℝ) (hgap:0<=gap)
  (hcut:(cutoff:ℝ)+gap<=(n:ℝ)/2):
  (aE G cutoff).card*gap^2<=
   (n:ℝ)^3*graphDegreeVariance G:=by
 have hmean:=ja G hn hdense
 have henergy:=i8 G cutoff
  (ex G) gap hgap (hcut.trans hmean)
 have hnreal:(0:ℝ)< n:=by exact_mod_cast hn
 have hn0:(n:ℝ)^3≠0:=ne_of_gt (pow_pos hnreal 3)
 have hdef:(n:ℝ)^3*graphDegreeVariance G=
   degreeDeviationEnergy G (ex G):=by
  unfold graphDegreeVariance
  field_simp
 rw [hdef]
 exact henergy
theorem dV {n:ℕ}
  (G:SimpleGraph (Fin n)) (cutoff:ℕ):
  (a8 G cutoff).card+
   (aE G cutoff).card=n:=by
 have h:=Finset.card_sdiff_add_card_eq_card
  (Finset.subset_univ (aE G cutoff))
 simpa [a8] using h
theorem iX {n:ℕ}
  (G:SimpleGraph (Fin n)) (U:Finset (Fin n)) (v:Fin n):
  G.degree v<=(G.neighborFinset v∩U).card+
   (Finset.univ \ U).card:=by
 have hsplit:=Finset.card_sdiff_add_card_inter (G.neighborFinset v) U
 have hsub:G.neighborFinset v \ U⊆(Finset.univ \ U:Finset (Fin n)):=by
  intro w hw
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hw).2⟩
 have hcard:=Finset.card_le_card hsub
 change (G.neighborFinset v \ U).card+(G.neighborFinset v∩U).card=
  G.degree v at hsplit
 omega
theorem ct {n:ℕ}
  (G:SimpleGraph (Fin n)) (cutoff:ℕ)
  (v:Fin n) (hv:v∈a8 G cutoff):
  cutoff<=(G.neighborFinset v∩a8 G cutoff).card+
   (aE G cutoff).card:=by
 let U:=a8 G cutoff
 let L:=aE G cutoff
 have hvU:v∈U:=hv
 have hvnot:v∉L:=(Finset.mem_sdiff.mp hvU).2
 have hdegree:cutoff<=G.degree v:=by
  have hnot:¬ G.degree v< cutoff:=by
   simpa [L,aE] using hvnot
  omega
 have hU:(G.neighborFinset v∩U).card+L.card>=G.degree v:=by
  have h:=iX G U v
  have hcomp:(Finset.univ \ U).card=L.card:=by
   simp [U,a8,L,aE]
  rw [hcomp] at h
  exact h
 change cutoff<=(G.neighborFinset v∩U).card+L.card
 omega
def fu {n:ℕ} (G:SimpleGraph (Fin n)) (B:Finset (Fin n)):
  Finset (Sym2 (Fin n)):=
 G.edgeFinset.filter (fun e=> ∃ v∈B,v∈e)
def d6 {n:ℕ} (G:SimpleGraph (Fin n)) (B:Finset (Fin n)):
  Finset (Sym2 (Fin n)):=
 G.edgeFinset.filter (fun e=> ¬ ∃ v∈B,v∈e)
theorem fk {n:ℕ}
  (G:SimpleGraph (Fin n)) (B:Finset (Fin n)):
  (d6 G B).card+(fu G B).card=
   G.edgeFinset.card:=by
 have h:=Finset.card_filter_add_card_filter_not
  (s:=G.edgeFinset) (fun e:Sym2 (Fin n)=> ∃ v∈B,v∈e)
 simpa only [fu,d6,add_comm] using h
theorem h9 {n:ℕ}
  (G:SimpleGraph (Fin n)) (B:Finset (Fin n)):
  (fu G B).card<=∑ v∈B,G.degree v:=by
 have hsubset:fu G B⊆
   B.biUnion (fun v=> G.incidenceFinset v):=by
  intro e he
  rcases Finset.mem_filter.mp he with ⟨heG,v,hvB,hve⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨v,hvB,?_⟩
  rw [G.incidenceFinset_eq_filter]
  exact Finset.mem_filter.mpr ⟨heG,hve⟩
 calc
  (fu G B).card<=(B.biUnion (fun v=> G.incidenceFinset v)).card:=
   Finset.card_le_card hsubset
  _<=∑ v∈B,(G.incidenceFinset v).card:=Finset.card_biUnion_le
  _=∑ v∈B,G.degree v:=by simp
theorem k3 {n:ℕ}
  (G:SimpleGraph (Fin n)) (cutoff:ℕ):
  (fu G (aE G cutoff)).card<=
   (aE G cutoff).card*cutoff:=by
 let B:=aE G cutoff
 have hsum:(∑ v∈B,G.degree v)<=B.card*cutoff:=by
  calc
   (∑ v∈B,G.degree v)<=∑ _v∈B,cutoff:=by
    apply Finset.sum_le_sum
    intro v hv
    have hlow:G.degree v< cutoff:=by
     simpa [B,aE] using hv
    omega
   _=B.card*cutoff:=by simp
 exact (h9 G B).trans hsum
theorem eY {n:ℕ}
  (G:SimpleGraph (Fin n)) (cutoff gap:ℕ)
  (hdense:n*n< 4*G.edgeFinset.card)
  (hcut:2*cutoff+2*gap<=n)
  (hsmall:(aE G cutoff).card<=4*gap):
  (a8 G cutoff).card*(a8 G cutoff).card<
   4*(d6 G (aE G cutoff)).card:=by
 let B:=aE G cutoff
 let U:=a8 G cutoff
 let R:=(d6 G B).card
 let D:=(fu G B).card
 let E:=G.edgeFinset.card
 let b:=B.card
 let m:=U.card
 have horder:m+b=n:=dV G cutoff
 have hsplit:R+D=E:=fk G B
 have hD:D<=b*cutoff:=k3 G cutoff
 change b<=4*gap at hsmall
 have hfactor:b*(4*cutoff+b)<=b*(2*n):=by
  apply Nat.mul_le_mul_left
  omega
 change m*m< 4*R
 change n*n< 4*E at hdense
 nlinarith
theorem fj {n:ℕ}
  (G:SimpleGraph (Fin n)) (B:Finset (Fin n)):
  (d6 G B).card=
   (G.induce ((Finset.univ \ B:Finset (Fin n)):Set (Fin n))).edgeFinset.card:=by
 let U:Finset (Fin n):=Finset.univ \ B
 have hset:d6 G B=
   G.edgeFinset.filter (fun e=> e.toFinset⊆U):=by
  ext e
  induction e using Sym2.ind with
  | _ u v=>
   simp [U,d6,Finset.subset_iff]
   intro _
   constructor
   ·intro h
    exact ⟨fun hu=> (h u hu).1 rfl,fun hv=> (h v hv).2 rfl⟩
   ·rintro ⟨hu,hv⟩ w hw
    exact ⟨fun h=> hu (h ▸ hw),fun h=> hv (h ▸ hw)⟩
 rw [hset]
 exact G.card_filter_edgeFinset_toFinset_subset U
theorem dq {n:ℕ}
  (G:SimpleGraph (Fin n)) (U:Finset (Fin n))
  (v:(U:Set (Fin n))):
  (G.induce (U:Set (Fin n))).degree v=
   (G.neighborFinset v.1∩U).card:=by
 have hmap:
   ((G.induce (U:Set (Fin n))).neighborFinset v).map
    (.subtype (·∈(U:Set (Fin n))))=
   G.neighborFinset v.1∩U:=by
  ext w
  simp
 have h:=congrArg Finset.card hmap
 rw [Finset.card_map] at h
 simpa only [SimpleGraph.card_neighborFinset_eq_degree] using h
theorem iA {n:ℕ}
  (G:SimpleGraph (Fin n)) (hn:0< n)
  (hdense:n*n< 4*G.edgeFinset.card)
  (cutoff gap:ℕ) (hgap:0< gap)
  (hcut:2*cutoff+2*gap<=n)
  (hvar:(n:ℝ)^3*graphDegreeVariance G<=4*(gap:ℝ)^3):
  ∃ U:Finset (Fin n),
   U.card+(Finset.univ \ U).card=n/\
   (Finset.univ \ U).card<=4*gap/\
   (∀ v∈U,cutoff<=(G.neighborFinset v∩U).card+
    (Finset.univ \ U).card)/\
   U.card*U.card<
    4*(d6 G (Finset.univ \ U)).card:=by
 let B:=aE G cutoff
 let U:=a8 G cutoff
 have hcutR:(cutoff:ℝ)+(gap:ℝ)<=(n:ℝ)/2:=by
  have hcut':(2:ℝ)*cutoff+2*gap<=n:=by
   exact_mod_cast hcut
  linarith
 have hlow:=cN G hn
  (Nat.le_of_lt hdense) cutoff (gap:ℝ)
  (by positivity) hcutR
 have hgapR:(0:ℝ)< gap:=by exact_mod_cast hgap
 have hB:B.card<=4*gap:=by
  change (B.card:ℝ)*(gap:ℝ)^2<=
   (n:ℝ)^3*graphDegreeVariance G at hlow
  have hBreal:(B.card:ℝ)<=4*gap:=by
   nlinarith [sq_pos_of_pos hgapR]
  exact_mod_cast hBreal
 refine ⟨U,?_,?_,?_,?_⟩
 ·have h:=dV G cutoff
  simpa [U,a8,B,aE] using h
 ·simpa [U,a8,B,aE] using hB
 ·intro v hv
  have h:=ct G cutoff v hv
  simpa [U,a8,B,aE] using h
 ·have h:=eY G cutoff gap
   hdense hcut hB
  simpa [U,a8,B,aE] using h
theorem fA {n:ℕ}
  (G:SimpleGraph (Fin n)) (hn:0< n)
  (hdense:n*n< 4*G.edgeFinset.card)
  (cutoff gap:ℕ) (hgap:0< gap)
  (hcut:2*cutoff+2*gap<=n)
  (hvar:(n:ℝ)^3*graphDegreeVariance G<=4*(gap:ℝ)^3):
  ∃ U:Finset (Fin n),
   U.card+(Finset.univ \ U).card=n/\
   (Finset.univ \ U).card<=4*gap/\
   (∀ v:(U:Set (Fin n)),
    cutoff<=(G.induce (U:Set (Fin n))).degree v+
     (Finset.univ \ U).card)/\
   U.card*U.card<
    4*(G.induce (U:Set (Fin n))).edgeFinset.card:=by
 obtain ⟨U,hcard,hbad,hdegree,hedges⟩:=
  iA G hn hdense cutoff gap hgap hcut hvar
 refine ⟨U,hcard,hbad,?_,?_⟩
 ·intro v
  simpa only [dq] using hdegree v.1 v.2
 ·have hbridge:=fj G (Finset.univ \ U)
  have hU:(Finset.univ \ (Finset.univ \ U):Finset (Fin n))=U:=by
   ext x
   simp
  rw [hU] at hbridge
  rw [hbridge] at hedges
  exact hedges
end
end Erdos809.NearRegularExtraction
namespace Erdos809.NearRegularExtraction
noncomputable section
open Classical Finset
theorem mn (n:ℕ) (G:SimpleGraph (Fin n))
  (i:Fin n):
  degree (al G) (ae n) i=
   (G.degree i:ℝ)/(n:ℝ):=by
 rw [al,cJ]
 simp only [ao,ae]
 rw [←Finset.sum_filter]
 rw [←G.neighborFinset_eq_filter]
 simp only [Finset.sum_const,nsmul_eq_mul,
  G.card_neighborFinset_eq_degree]
 ring
theorem mJ (n:ℕ) (G:SimpleGraph (Fin n))
  (hn:0< n):
  bi (al G) (ae n)=
   2*(G.edgeFinset.card:ℝ)/(n:ℝ)^2:=by
 have hmass:=bf G hn
 have hmean:bi (al G) (ae n)=
   2*ah G.Adj (ae n):=by
  unfold bi ah
  simp_rw [←cJ]
  change (∑ i:Fin n,
   ae n i*degree (al G)
    (ae n) i)=
   2*((1/2:ℝ)*∑ i:Fin n,
    ae n i*degree (a9 G.Adj)
     (ae n) i)
  simp only [al]
  ring
 rw [hmean,hmass]
 rw [←G.card_edgeSet]
 simp only [Nat.card_eq_fintype_card]
 ring
theorem graphDegreeVariance_eq_weighted {n:ℕ}
  (G:SimpleGraph (Fin n)) (hn:0< n):
  graphDegreeVariance G=
   ax (al G) (ae n):=by
 have hn0:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr hn.ne'
 have hd (i:Fin n):=mn n G i
 have hm:=mJ n G hn
 unfold graphDegreeVariance degreeDeviationEnergy ex
 rw [show ax (al G) (ae n)=
   ∑ i:Fin n,
    ((G.degree i:ℝ)-2*(G.edgeFinset.card:ℝ)/(n:ℝ))^2/
     (n:ℝ)^3 by
  unfold ax
  apply Finset.sum_congr rfl
  intro i _
  rw [hd i,hm]
  simp only [ae]
  field_simp]
 rw [Finset.sum_div]
end
end Erdos809.NearRegularExtraction
namespace Erdos809
open Finset
def aI {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b)):
  SimpleGraph (Fin a ⊕ Fin b):=
 G ⊓ ((⊤:SimpleGraph (Fin a)) ⊕g (⊤:SimpleGraph (Fin b)))
noncomputable def ap {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b)):ℕ:=
 by classical exact (aI G).edgeFinset.card
noncomputable def bQ {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b))
  (v:Fin a ⊕ Fin b):ℕ:=
 by classical exact (aI G).degree v
noncomputable def aL {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b)):
  Finset (Fin a × Fin b):=by
 classical
 exact (univ:Finset (Fin a × Fin b)).filter
  (fun p=> ¬ G.Adj (.inl p.1) (.inr p.2))
noncomputable def aj {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b)):ℕ:=
 (aL G).card
noncomputable def af {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b))
  (v:Fin a ⊕ Fin b):ℕ:=by
 classical
 exact match v with
  | .inl i=> ((aL G).filter (fun p=> p.1=i)).card
  | .inr j=> ((aL G).filter (fun p=> p.2=j)).card
@[simp] theorem missingCrossDegree_inl {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) [DecidableRel G.Adj] (i:Fin a):
  af G (.inl i)=
   ((univ:Finset (Fin b)).filter
    (fun j=> ¬ G.Adj (.inl i) (.inr j))).card:=by
 classical
 have memE (p:Fin a × Fin b):
   p∈aL G↔¬ G.Adj (.inl p.1) (.inr p.2):=by
  simp [aL]
 change ((aL G).filter (fun p=> p.1=i)).card=_
 refine Finset.card_bij (fun p _=> p.2) ?_ ?_ ?_
 ·intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hE,hi⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  simpa [hi] using (memE p).mp hE
 ·intro p hp q hq h
  have hp1:=(Finset.mem_filter.mp hp).2
  have hq1:=(Finset.mem_filter.mp hq).2
  exact Prod.ext (hp1.trans hq1.symm) h
 ·intro j hj
  refine ⟨(i,j),?_,rfl⟩
  apply Finset.mem_filter.mpr
  constructor
  ·exact (memE (i,j)).mpr (by simpa using (Finset.mem_filter.mp hj).2)
  ·rfl
@[simp] theorem missingCrossDegree_inr {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) [DecidableRel G.Adj] (j:Fin b):
  af G (.inr j)=
   ((univ:Finset (Fin a)).filter
    (fun i=> ¬ G.Adj (.inl i) (.inr j))).card:=by
 classical
 have memE (p:Fin a × Fin b):
   p∈aL G↔¬ G.Adj (.inl p.1) (.inr p.2):=by
  simp [aL]
 change ((aL G).filter (fun p=> p.2=j)).card=_
 refine Finset.card_bij (fun p _=> p.1) ?_ ?_ ?_
 ·intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hE,hj⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  simpa [hj] using (memE p).mp hE
 ·intro p hp q hq h
  have hp2:=(Finset.mem_filter.mp hp).2
  have hq2:=(Finset.mem_filter.mp hq).2
  exact Prod.ext h (hp2.trans hq2.symm)
 ·intro i hi
  refine ⟨(i,j),?_,rfl⟩
  apply Finset.mem_filter.mpr
  constructor
  ·exact (memE (i,j)).mpr (by simpa using (Finset.mem_filter.mp hi).2)
  ·rfl
theorem g6
  {V:Type*} [Fintype V] [DecidableEq V]
  (H:SimpleGraph V) [DecidableRel H.Adj] (Z:Finset V)
  (hcover:∀ u v,H.Adj u v->u∈Z\/v∈Z):
  H.edgeFinset.card<=∑ z∈Z,H.degree z:=by
 classical
 have hsubset:H.edgeFinset⊆Z.biUnion (fun z=> H.incidenceFinset z):=by
  intro e he
  induction e using Sym2.ind with
  | _ u v=>
   have huv:H.Adj u v:=by simpa using he
   rcases hcover u v huv with hz | hz
   ·exact Finset.mem_biUnion.mpr ⟨u,hz,by simpa using huv⟩
   ·exact Finset.mem_biUnion.mpr ⟨v,hz,
     by simpa [SimpleGraph.mk'_mem_incidenceSet_iff] using huv⟩
 calc
  H.edgeFinset.card<=(Z.biUnion (fun z=> H.incidenceFinset z)).card:=
   Finset.card_le_card hsubset
  _<=∑ z∈Z,(H.incidenceFinset z).card:=Finset.card_biUnion_le
  _=∑ z∈Z,H.degree z:=by simp
theorem eb
  {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b)) (Z:Finset (Fin a ⊕ Fin b))
  (hcover:∀ u v,(aI G).Adj u v->u∈Z\/v∈Z):
  ap G<=∑ z∈Z,bQ G z:=by
 classical
 exact g6 (aI G) Z hcover
theorem ku
  {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b)) (Z:Finset (Fin a ⊕ Fin b)):
  (∑ z∈Z,af G z)<=
   aj G+Z.card*Z.card:=by
 classical
 let L:Finset (Fin a):=univ.filter (fun i=> Sum.inl i∈Z)
 let R:Finset (Fin b):=univ.filter (fun j=> Sum.inr j∈Z)
 let E:=aL G
 let EL:=E.filter (fun p=> p.1∈L)
 let ER:=E.filter (fun p=> p.2∈R)
 have hsplit:
   (∑ z∈Z,af G z)=
    (∑ i∈L,af G (.inl i))+
    (∑ j∈R,af G (.inr j)):=by
  calc
   (∑ z∈Z,af G z)=
     ∑ z:Fin a ⊕ Fin b,
      if z∈Z then af G z else 0:=by
       rw [Finset.sum_ite_mem_eq]
   _=(∑ i:Fin a,if Sum.inl i∈Z then af G (.inl i) else 0)+
     (∑ j:Fin b,if Sum.inr j∈Z then af G (.inr j) else 0):=by
       rw [Fintype.sum_sum_type]
   _=(∑ i∈L,af G (.inl i))+
     (∑ j∈R,af G (.inr j)):=by
      simp only [L,R,Finset.sum_filter]
 have hleft:(∑ i∈L,af G (.inl i))=EL.card:=by
  simpa only [af,E,EL] using
   (Finset.sum_card_fiberwise_eq_card_filter (aL G) L Prod.fst)
 have hright:(∑ j∈R,af G (.inr j))=ER.card:=by
  simpa only [af,E,ER] using
   (Finset.sum_card_fiberwise_eq_card_filter (aL G) R Prod.snd)
 have hunion:EL∪ER⊆E:=by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  ·exact (Finset.mem_filter.mp hp).1
  ·exact (Finset.mem_filter.mp hp).1
 have hinter:EL∩ER⊆L.product R:=by
  intro p hp
  rcases Finset.mem_inter.mp hp with ⟨hpL,hpR⟩
  exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hpL).2,
   (Finset.mem_filter.mp hpR).2⟩
 have hL:L.card<=Z.card:=by
  have hsub:L.image Sum.inl⊆Z:=by
   intro x hx
   rcases Finset.mem_image.mp hx with ⟨i,hi,rfl⟩
   exact (Finset.mem_filter.mp hi).2
  calc
   L.card=(L.image Sum.inl).card:=
    (Finset.card_image_of_injective L Sum.inl_injective).symm
   _<=Z.card:=Finset.card_le_card hsub
 have hR:R.card<=Z.card:=by
  have hsub:R.image Sum.inr⊆Z:=by
   intro x hx
   rcases Finset.mem_image.mp hx with ⟨j,hj,rfl⟩
   exact (Finset.mem_filter.mp hj).2
  calc
   R.card=(R.image Sum.inr).card:=
    (Finset.card_image_of_injective R Sum.inr_injective).symm
   _<=Z.card:=Finset.card_le_card hsub
 rw [hsplit,hleft,hright,aj]
 calc
  EL.card+ER.card=(EL∪ER).card+(EL∩ER).card:=
   (Finset.card_union_add_card_inter EL ER).symm
  _<=E.card+(L.product R).card:=
   Nat.add_le_add (Finset.card_le_card hunion) (Finset.card_le_card hinter)
  _=E.card+L.card*R.card:=by simp
  _<=E.card+Z.card*Z.card:=Nat.add_le_add_left (Nat.mul_le_mul hL hR) _
theorem cd
  {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b)):
  (∑ v:Fin a ⊕ Fin b,af G v)=
   2*aj G:=by
 classical
 have hleft:(∑ i:Fin a,af G (.inl i))=
   (aL G).card:=by
  simpa [af] using
   (Finset.sum_card_fiberwise_eq_card_filter
    (aL G) (univ:Finset (Fin a)) Prod.fst)
 have hright:(∑ j:Fin b,af G (.inr j))=
   (aL G).card:=by
  simpa [af] using
   (Finset.sum_card_fiberwise_eq_card_filter
    (aL G) (univ:Finset (Fin b)) Prod.snd)
 rw [Fintype.sum_sum_type,hleft,hright]
 simp [aj,two_mul]
theorem eh
  {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b))
  (Z:Finset (Fin a ⊕ Fin b)) (δ:ℕ)
  (hcover:∀ u v,(aI G).Adj u v->u∈Z\/v∈Z)
  (hgap:∀ z∈Z,bQ G z+δ<=af G z)
  (hsmall:Z.card<=δ):
  ap G<=aj G:=by
 have hI:=eb G Z hcover
 have hsum:(∑ z∈Z,bQ G z)+Z.card*δ<=
   ∑ z∈Z,af G z:=by
  have h:=Finset.sum_le_sum (s:=Z) (fun z hz=> hgap z hz)
  simpa [Finset.sum_add_distrib] using h
 have hm:=ku G Z
 have hquad:Z.card*Z.card<=Z.card*δ:=Nat.mul_le_mul_left _ hsmall
 omega
noncomputable def bO {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b)):
  Finset (Fin a × Fin b):=by
 classical
 exact (univ:Finset (Fin a × Fin b)).filter
  (fun p=> G.Adj (.inl p.1) (.inr p.2))
noncomputable def jl {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b)):
  Finset (Sym2 (Fin a ⊕ Fin b)):=by
 classical
 exact G.edgeFinset.filter
  (fun e=> ∃ i:Fin a,∃ j:Fin b,e=s(Sum.inl i,Sum.inr j))
theorem mA (a b:ℕ):
  Function.Injective (fun p:Fin a × Fin b=> s(Sum.inl p.1,Sum.inr p.2)):=by
 intro ⟨i,j⟩ ⟨i',j'⟩ h
 change s(Sum.inl i,Sum.inr j)=s(Sum.inl i',Sum.inr j') at h
 rcases Sym2.eq_iff.mp h with h | h
 ·have hi:i=i':=Sum.inl_injective h.1
  have hj:j=j':=Sum.inr_injective h.2
  exact Prod.ext hi hj
 ·cases h.1
theorem lL {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)):
  jl G=(bO G).image
   (fun p=> s(Sum.inl p.1,Sum.inr p.2)):=by
 classical
 ext e
 constructor
 ·intro he
  rcases Finset.mem_filter.mp he with ⟨heG,i,j,rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨(i,j),?_,rfl⟩
  simpa [bO] using heG
 ·intro he
  rcases Finset.mem_image.mp he with ⟨⟨i,j⟩,hp,rfl⟩
  apply Finset.mem_filter.mpr
  constructor
  ·simpa [bO] using hp
  ·exact ⟨i,j,rfl⟩
theorem mL {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)):
  (jl G).card=(bO G).card:=by
 rw [lL]
 exact Finset.card_image_of_injective _ (mA a b)
theorem jq {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b))
  [DecidableRel G.Adj] [DecidableRel (aI G).Adj]:
  (aI G).edgeFinset=
   G.edgeFinset.filter (fun e=> ¬ ∃ i:Fin a,∃ j:Fin b,
    e=s(Sum.inl i,Sum.inr j)):=by
 classical
 ext e
 induction e using Sym2.ind with
 | _ u v=>
  rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
  simp only [Finset.mem_filter,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
  rcases u with i | j<;> rcases v with i' | j'
  ·simp [aI]
   intro h heq
   exact G.ne_of_adj h (congrArg Sum.inl heq)
  ·simp [aI]
  ·simp [aI]
  ·simp [aI]
   intro h heq
   exact G.ne_of_adj h (congrArg Sum.inr heq)
theorem cV {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b)):
  Nat.card G.edgeSet+aj G=a*b+ap G:=by
 classical
 have hEdges:(jl G).card+ap G=Nat.card G.edgeSet:=by
  have h:=Finset.card_filter_add_card_filter_not
   (s:=G.edgeFinset)
   (p:=fun e:Sym2 (Fin a ⊕ Fin b)=>
    ∃ i:Fin a,∃ j:Fin b,e=s(Sum.inl i,Sum.inr j))
  rw [←jq G] at h
  simpa only [jl,ap,SimpleGraph.edgeFinset_card,
   Nat.card_eq_fintype_card] using h
 have hPairs:(bO G).card+aj G=a*b:=by
  have h:=Finset.card_filter_add_card_filter_not
   (s:=(Finset.univ:Finset (Fin a × Fin b)))
   (p:=fun p:Fin a × Fin b=> G.Adj (.inl p.1) (.inr p.2))
  simpa only [bO,aj,aL,
   Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using h
 have hCross:=mL G
 omega
theorem a6 {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b))
  (hexcess:(a+b)*(a+b)/4< Nat.card G.edgeSet):
  aj G< ap G:=by
 have hproduct:a*b<=(a+b)*(a+b)/4:=by
  apply (Nat.le_div_iff_mul_le (by norm_num:0< 4)).mpr
  nlinarith [sq_nonneg ((a:ℤ)-(b:ℤ))]
 have hcount:=cV G
 omega
end Erdos809
namespace Erdos809
open Finset
noncomputable def d4 {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b))
  (A':Finset (Fin a)) (S:Finset (Fin b)):Finset (Fin a × Fin b):=by
 classical
 exact (A'.product S).filter (fun p=> G.Adj (.inl p.1) (.inr p.2))
theorem cD {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b))
  (A':Finset (Fin a)) (S:Finset (Fin b)):
  A'.card*S.card<=(d4 G A' S).card+aj G:=by
 classical
 let P:=A'.product S
 let R:=P.filter (fun p=> ¬ G.Adj (.inl p.1) (.inr p.2))
 have hsplit:(d4 G A' S).card+R.card=P.card:=by
  simpa [d4,P,R] using
   (Finset.card_filter_add_card_filter_not (s:=P)
    (fun p=> G.Adj (.inl p.1) (.inr p.2)))
 have hsub:R⊆aL G:=by
  intro p hp
  have hp':=Finset.mem_filter.mp hp
  simpa [aL] using hp'.2
 have hmissing:=Finset.card_le_card hsub
 have hmissing':R.card<=aj G:=by
  simpa [aj] using hmissing
 have hproduct:P.card=A'.card*S.card:=by simp [P]
 omega
end Erdos809
namespace Erdos809
open Finset
variable {a b:ℕ}
noncomputable def aV (G:SimpleGraph (Fin a ⊕ Fin b))
  (x z:Fin a):Finset (Fin b):=by
 classical
 exact univ.filter fun t=> G.Adj (.inl x) (.inr t)/\G.Adj (.inl z) (.inr t)
noncomputable def cq (G:SimpleGraph (Fin a ⊕ Fin b))
  (S:Finset (Fin b)) (x:Fin a):Finset (Fin b):=by
 classical
 exact S.filter fun t=> G.Adj (.inl x) (.inr t)
noncomputable def bT (G:SimpleGraph (Fin a ⊕ Fin b))
  (A:Finset (Fin a)) (y w:Fin b):Finset (Fin a):=by
 classical
 exact A.filter fun c=> G.Adj (.inl c) (.inr y)/\G.Adj (.inl c) (.inr w)
def gl (G:SimpleGraph (Fin a ⊕ Fin b))
  (x z:Fin a) (y w:Fin b):Prop:=
 ∃ q:Fin 7->Fin a ⊕ Fin b,
  Function.Injective q/\
  (∀ i:Fin 7,G.Adj (q i) (q (i+1)))/\
  (∃ i:Fin 7,s(q i,q (i+1))=s(Sum.inl x,Sum.inr y))/\
  (∃ i:Fin 7,s(q i,q (i+1))=s(Sum.inl z,Sum.inr w))
theorem fU
  (G:SimpleGraph (Fin a ⊕ Fin b)) {K:Type*}
  (C:G.EdgeLabeling K) (hRainbow:ab 7 G C)
  {x z:Fin a} {y w:Fin b}
  (hxy:G.Adj (.inl x) (.inr y)) (hzw:G.Adj (.inl z) (.inr w))
  (hne:s(Sum.inl x,Sum.inr y)≠s(Sum.inl z,Sum.inr w))
  (hcycle:gl G x z y w):
  C.get (.inl x) (.inr y) hxy≠C.get (.inl z) (.inr w) hzw:=by
 obtain ⟨q,hq,hAdj,⟨i,hi⟩,⟨j,hj⟩⟩:=hcycle
 have hne':(⟨s(Sum.inl x,Sum.inr y),hxy⟩:G.edgeSet)≠
   ⟨s(Sum.inl z,Sum.inr w),hzw⟩:=
  fun h=> hne (congrArg Subtype.val h)
 have hcycle':l0 (m:=7) G
   ⟨s(Sum.inl x,Sum.inr y),hxy⟩
   ⟨s(Sum.inl z,Sum.inr w),hzw⟩:=
  ⟨q,hq,hAdj,i,j,Subtype.ext hi,Subtype.ext hj⟩
 exact jx G C hRainbow hne' hcycle'
theorem fe {V:Type*} [DecidableEq V]
  (T:Finset V) (hT:2< T.card) (x y:V):
  ∃ z∈T,z≠x/\z≠y:=by
 by_contra h
 push Not at h
 have hsub:T⊆{x,y}:=by
  intro z hz
  by_cases hx:z=x
  ·simp [hx]
  ·simp [h z hz hx]
 have hcard:=Finset.card_le_card hsub
 have htwo:({x,y}:Finset V).card<=2:=by
  by_cases hxy:x=y<;> simp [hxy]
 omega
theorem mK {V:Type*} [DecidableEq V]
  (T:Finset V) (hT:1< T.card) (x:V):
  ∃ z∈T,z≠x:=by
 by_contra h
 push Not at h
 have hsub:T⊆{x}:=by
  intro z hz
  simpa using h z hz
 have hcard:=Finset.card_le_card hsub
 simp at hcard
 omega
theorem mV {V:Type*} (G:SimpleGraph V)
  (x₀ x₁ x₂ x₃ x₄ x₅ x₆:V)
  (hd:[x₀,x₁,x₂,x₃,x₄,x₅,x₆].Nodup)
  (h₀₁:G.Adj x₀ x₁) (h₁₂:G.Adj x₁ x₂)
  (h₂₃:G.Adj x₂ x₃) (h₃₄:G.Adj x₃ x₄)
  (h₄₅:G.Adj x₄ x₅) (h₅₆:G.Adj x₅ x₆)
  (h₆₀:G.Adj x₆ x₀):
  Function.Injective (![x₀,x₁,x₂,x₃,x₄,x₅,x₆]:Fin 7->V)/\
   ∀ i:Fin 7,G.Adj
    (![x₀,x₁,x₂,x₃,x₄,x₅,x₆] i)
    (![x₀,x₁,x₂,x₃,x₄,x₅,x₆] (i+1)):=by
 let q:Fin 7->V:=![x₀,x₁,x₂,x₃,x₄,x₅,x₆]
 change Function.Injective q/\∀ i:Fin 7,G.Adj (q i) (q (i+1))
 constructor
 ·intro i j hij
  fin_cases i<;> fin_cases j<;> simp_all [q,List.nodup_cons]
 ·intro i
  fin_cases i<;> simp [q,h₀₁,h₁₂,h₂₃,h₃₄,h₄₅,h₅₆,h₆₀]
theorem gJ
  (G:SimpleGraph (Fin a ⊕ Fin b)) (A:Finset (Fin a)) (S:Finset (Fin b))
  (u v:Fin a) (huv:G.Adj (.inl u) (.inl v))
  (huA:u∉A) (hvA:v∉A)
  (hS:∀ t∈S,G.Adj (.inl u) (.inr t)/\G.Adj (.inl v) (.inr t))
  (hScard:2< S.card)
  (hCommonRight:∀ x∈A,∀ z∈A,
   2< (aV G x z).card)
  (hRightDegree:∀ x∈A,2< (cq G S x).card)
  (hCommonLeft:∀ y∈S,∀ w∈S,
   1< (bT G A y w).card)
  {x z:Fin a} {y w:Fin b}
  (hxA:x∈A) (hzA:z∈A) (hyS:y∈S) (hwS:w∈S)
  (hxy:G.Adj (.inl x) (.inr y)) (hzw:G.Adj (.inl z) (.inr w))
  (hne:s(Sum.inl x,Sum.inr y)≠s(Sum.inl z,Sum.inr w)):
  gl G x z y w:=by
 classical
 have huv_ne:u≠v:=by
  intro h
  subst v
  exact huv.ne rfl
 have hux:u≠x:=by
  intro h
  exact huA (h.symm ▸ hxA)
 have hvx:v≠x:=by
  intro h
  exact hvA (h.symm ▸ hxA)
 have huz:u≠z:=by
  intro h
  exact huA (h.symm ▸ hzA)
 have hvz:v≠z:=by
  intro h
  exact hvA (h.symm ▸ hzA)
 by_cases hxz:x=z
 ·subst z
  have hyw:y≠w:=by
   intro h
   subst w
   exact hne rfl
  obtain ⟨s₀,hs₀S,hs₀y,hs₀w⟩:=fe S hScard y w
  obtain ⟨c,hcmem,hcx⟩:=mK
   (bT G A s₀ y)
   (hCommonLeft s₀ hs₀S y hyS) x
  have hcA:c∈A:=(Finset.mem_filter.mp (show c∈A.filter _ from hcmem)).1
  have hcs:G.Adj (.inl c) (.inr s₀):=
   (Finset.mem_filter.mp (show c∈A.filter _ from hcmem)).2.1
  have hcy:G.Adj (.inl c) (.inr y):=
   (Finset.mem_filter.mp (show c∈A.filter _ from hcmem)).2.2
  have huc:u≠c:=by
   intro h
   exact huA (h.symm ▸ hcA)
  have hvc:v≠c:=by
   intro h
   exact hvA (h.symm ▸ hcA)
  have hnodup:
    ([Sum.inl u,Sum.inr s₀,Sum.inl c,Sum.inr y,
     Sum.inl x,Sum.inr w,Sum.inl v]:List (Fin a ⊕ Fin b)).Nodup:=by
   simp_all [List.nodup_cons,eq_comm]
  have hwalk:=mV G _ _ _ _ _ _ _ hnodup
   (hS s₀ hs₀S).1 hcs.symm hcy hxy.symm hzw (hS w hwS).2.symm huv.symm
  refine ⟨![Sum.inl u,Sum.inr s₀,Sum.inl c,Sum.inr y,
    Sum.inl x,Sum.inr w,Sum.inl v],?_,?_,⟨3,?_⟩,⟨4,?_⟩⟩
  ·exact hwalk.1
  ·exact hwalk.2
  ·simp [Sym2.eq_swap]
  ·simp
 ·by_cases hyw:y=w
  ·subst w
   obtain ⟨s₀,hs₀mem,hs₀y,_⟩:=fe
    (cq G S x)
    (hRightDegree x hxA) y y
   have hs₀S:s₀∈S:=(Finset.mem_filter.mp (show s₀∈S.filter _ from hs₀mem)).1
   have hxs:G.Adj (.inl x) (.inr s₀):=
    (Finset.mem_filter.mp (show s₀∈S.filter _ from hs₀mem)).2
   obtain ⟨t,htmem,hty,hts₀⟩:=fe
    (cq G S z)
    (hRightDegree z hzA) y s₀
   have htS:t∈S:=(Finset.mem_filter.mp (show t∈S.filter _ from htmem)).1
   have hzt:G.Adj (.inl z) (.inr t):=
    (Finset.mem_filter.mp (show t∈S.filter _ from htmem)).2
   have hnodup:
     ([Sum.inl u,Sum.inr s₀,Sum.inl x,Sum.inr y,
      Sum.inl z,Sum.inr t,Sum.inl v]:List (Fin a ⊕ Fin b)).Nodup:=by
    simp_all [List.nodup_cons,eq_comm]
   have hwalk:=mV G _ _ _ _ _ _ _ hnodup
    (hS s₀ hs₀S).1 hxs.symm hxy hzw.symm hzt (hS t htS).2.symm huv.symm
   refine ⟨![Sum.inl u,Sum.inr s₀,Sum.inl x,Sum.inr y,
    Sum.inl z,Sum.inr t,Sum.inl v],?_,?_,⟨2,?_⟩,⟨3,?_⟩⟩
   ·exact hwalk.1
   ·exact hwalk.2
   ·simp
   ·simp [Sym2.eq_swap]
  ·obtain ⟨t,htmem,hty,htw⟩:=fe
    (aV G x z)
    (hCommonRight x hxA z hzA) y w
   have hxt:G.Adj (.inl x) (.inr t):=
    (Finset.mem_filter.mp (show t∈(univ:Finset (Fin b)).filter _ from htmem)).2.1
   have hzt:G.Adj (.inl z) (.inr t):=
    (Finset.mem_filter.mp (show t∈(univ:Finset (Fin b)).filter _ from htmem)).2.2
   have hnodup:
     ([Sum.inl u,Sum.inl v,Sum.inr y,Sum.inl x,
      Sum.inr t,Sum.inl z,Sum.inr w]:List (Fin a ⊕ Fin b)).Nodup:=by
    simp_all [List.nodup_cons,eq_comm]
   have hwalk:=mV G _ _ _ _ _ _ _ hnodup huv (hS y hyS).2
    hxy.symm hxt hzt.symm hzw (hS w hwS).1.symm
   refine ⟨![Sum.inl u,Sum.inl v,Sum.inr y,Sum.inl x,
    Sum.inr t,Sum.inl z,Sum.inr w],?_,?_,⟨2,?_⟩,⟨5,?_⟩⟩
   ·exact hwalk.1
   ·exact hwalk.2
   ·simp [Sym2.eq_swap]
   ·simp
theorem dS
  (G:SimpleGraph (Fin a ⊕ Fin b)) (A:Finset (Fin a)) (S:Finset (Fin b))
  (u v:Fin a) (huv:G.Adj (.inl u) (.inl v))
  (huA:u∉A) (hvA:v∉A)
  (hS:∀ t∈S,G.Adj (.inl u) (.inr t)/\G.Adj (.inl v) (.inr t))
  (hScard:2< S.card)
  (hCommonRight:∀ x∈A,∀ z∈A,
   2< (aV G x z).card)
  (hRightDegree:∀ x∈A,2< (cq G S x).card)
  (hCommonLeft:∀ y∈S,∀ w∈S,
   1< (bT G A y w).card)
  {K:Type*} (C:G.EdgeLabeling K) (hRainbow:ab 7 G C)
  {x z:Fin a} {y w:Fin b}
  (hxA:x∈A) (hzA:z∈A) (hyS:y∈S) (hwS:w∈S)
  (hxy:G.Adj (.inl x) (.inr y)) (hzw:G.Adj (.inl z) (.inr w))
  (hne:s(Sum.inl x,Sum.inr y)≠s(Sum.inl z,Sum.inr w)):
  C.get (.inl x) (.inr y) hxy≠C.get (.inl z) (.inr w) hzw:=by
 exact fU G C hRainbow hxy hzw hne
  (gJ G A S u v huv huA hvA hS
   hScard hCommonRight hRightDegree hCommonLeft hxA hzA hyS hwS hxy hzw hne)
end Erdos809
namespace Erdos809.NearRegular
noncomputable section
open Classical
variable {V:Type*} [Fintype V] [DecidableEq V]
def aw (G:SimpleGraph V) (x y:V) (S:Finset V):Prop:=
 ∃ a b:V,G.Adj x a/\G.Adj a b/\G.Adj b y/\
  a∉S/\b∉S/\a≠y/\b≠x
def aa (G:SimpleGraph V) (x y:V) (S:Finset V):Finset V:=
 G.neighborFinset x \ (S∪{y})
theorem gZ {G:SimpleGraph V} {x y z:V} {S:Finset V}:
  z∈aa G x y S↔G.Adj x z/\z∉S/\z≠y:=by
 simp only [aa,Finset.mem_sdiff,SimpleGraph.mem_neighborFinset,
  Finset.mem_union,Finset.mem_singleton]
 tauto
theorem bS (G:SimpleGraph V)
  (x y:V) (S:Finset V) (hpath:¬ aw G x y S):
  ∀ a∈aa G x y S,
   ∀ b∈aa G y x S,¬ G.Adj a b:=by
 intro a ha b hb hab
 obtain ⟨hxa,haS,hay⟩:=gZ.mp ha
 obtain ⟨hyb,hbS,hbx⟩:=gZ.mp hb
 apply hpath
 exact ⟨a,b,hxa,hab,G.symm.symm y b hyb,haS,hbS,hay,hbx⟩
theorem iD (G:SimpleGraph V)
  (x y z:V) (S:Finset V) (hpath:¬ aw G x y S)
  (hzA:z∈aa G x y S)
  (hzB:z∈aa G y x S):
  Disjoint (G.neighborFinset z)
   (aa G x y S∪aa G y x S):=by
 apply Finset.disjoint_left.mpr
 intro w hw hAB
 have hzw:G.Adj z w:=(G.mem_neighborFinset z w).mp hw
 rcases Finset.mem_union.mp hAB with hwA | hwB
 ·exact (bS G x y S hpath w hwA z hzB)
   (G.symm.symm z w hzw)
 ·exact (bS G x y S hpath z hzA w hwB) hzw
theorem k8 (G:SimpleGraph V)
  (x y z:V) (S:Finset V) (hpath:¬ aw G x y S)
  (hzA:z∈aa G x y S)
  (hzB:z∈aa G y x S):
  G.degree z+
   (aa G x y S∪aa G y x S).card<=
    Fintype.card V:=by
 have hdisj:=iD G x y z S hpath hzA hzB
 have hcard:=Finset.card_union_of_disjoint hdisj
 have hle:
   (G.neighborFinset z∪
    (aa G x y S∪aa G y x S)).card<=
     (Finset.univ:Finset V).card:=
  Finset.card_le_card (Finset.subset_univ _)
 rw [hcard] at hle
 simpa [SimpleGraph.card_neighborFinset_eq_degree] using hle
theorem bH (G:SimpleGraph V)
  (x y:V) (S:Finset V):
  G.degree x<=(aa G x y S).card+S.card+1:=by
 let N:=G.neighborFinset x
 let T:=S∪{y}
 have hsplit:=Finset.card_sdiff_add_card_inter N T
 have hinter:(N∩T).card<=T.card:=
  Finset.card_le_card (Finset.inter_subset_right)
 have hT:T.card<=S.card+1:=by
  simpa [T] using Finset.card_union_le S ({y}:Finset V)
 change (N \ T).card+(N∩T).card=N.card at hsplit
 change (N \ T).card+(N∩T).card=G.degree x at hsplit
 have hclean:(N \ T).card=(aa G x y S).card:=rfl
 omega
theorem iY (G:SimpleGraph V)
  (x y z:V) (S:Finset V) (hpath:¬ aw G x y S)
  (hzA:z∈aa G x y S)
  (hzB:z∈aa G y x S):
  (aa G x y S \ aa G y x S).card+
   G.degree y+G.degree z<=Fintype.card V+S.card+1:=by
 let A:=aa G x y S
 let B:=aa G y x S
 have hsplit:=Finset.card_sdiff_add_card A B
 have hdegY:=bH G y x S
 have hdegZ:=k8 G x y z S hpath hzA hzB
 change (A \ B).card+B.card=(A∪B).card at hsplit
 change G.degree y<=B.card+S.card+1 at hdegY
 change G.degree z+(A∪B).card<=Fintype.card V at hdegZ
 change (A \ B).card+G.degree y+G.degree z<=
  Fintype.card V+S.card+1
 omega
theorem e1 (G:SimpleGraph V)
  (x y a:V) (S:Finset V) (hpath:¬ aw G x y S)
  (ha:a∈aa G x y S):
  G.neighborFinset a∩aa G x y S⊆
   aa G x y S \ aa G y x S:=by
 intro w hw
 obtain ⟨hAw,hwA⟩:=Finset.mem_inter.mp hw
 refine Finset.mem_sdiff.mpr ⟨hwA,?_⟩
 intro hwB
 exact (bS G x y S hpath a ha w hwB)
  ((G.mem_neighborFinset a w).mp hAw)
def aX (G:SimpleGraph V):Prop:=
 ∀ u v:V,u≠v->∀ S:Finset V,S.card<=10->
  u∉S->v∉S->aw G u v S
theorem c7 {n k:ℕ}
  (G:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin k))
  (hC:ab 7 G C)
  (hrobust:aX G)
  {p x y z w:Fin n}
  (hxy:G.Adj x y) (hzw:G.Adj z w)
  (hxp:G.Adj x p) (hpz:G.Adj p z)
  (hpy:p≠y) (hpw:p≠w)
  (hxz:x≠z) (hxw:x≠w) (hyz:y≠z) (hyw:y≠w):
  C.get x y hxy≠C.get z w hzw:=by
 let S:Finset (Fin n):={x,p,z}
 have hS:S.card<=10:=by
  have hthree:({x,p,z}:Finset (Fin n)).card<=3:=Finset.card_le_three
  dsimp [S]
  omega
 have hwS:w∉S:=by
  simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or]
  exact ⟨hxw.symm,hpw.symm,hzw.ne.symm⟩
 have hyS:y∉S:=by
  simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or]
  exact ⟨hxy.ne.symm,hpy.symm,hyz⟩
 obtain ⟨a,b,hwa,hab,hby,haS,hbS,hay,hbw⟩:=
  hrobust w y hyw.symm S hS hwS hyS
 let v:Fin 7->Fin n:=![y,x,p,z,w,a,b]
 have hv:Function.Injective v:=by
  intro i j hij
  fin_cases i<;> fin_cases j<;> simp_all [v,S]
 have hcycle:∀ i:Fin 7,G.Adj (v i) (v (i+1)):=by
  intro i
  fin_cases i<;> simp [v,G.symm.symm x y hxy,hxp,hpz,hzw,
   hwa,hab,hby]
 have hcolors:=hC v hv hcycle
 have h03:C.get (v 0) (v (0+1)) (hcycle 0)≠
   C.get (v 3) (v (3+1)) (hcycle 3):=
  hcolors.ne (by decide)
 have hleft:C.get (v 0) (v (0+1)) (hcycle 0)=C.get x y hxy:=by
  change C.get y x (hcycle 0)=C.get x y hxy
  simpa using C.get_comm x y (hcycle 0)
 have hright:C.get (v 3) (v (3+1)) (hcycle 3)=C.get z w hzw:=by
  rfl
 rw [hleft,hright] at h03
 exact h03
theorem e6 {n k:ℕ}
  (G:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin k))
  (hC:ab 7 G C)
  (hrobust:aX G)
  {u a b c v:Fin n}
  (hua:G.Adj u a) (hab:G.Adj a b) (hbc:G.Adj b c)
  (hcv:G.Adj c v) (hac:a≠c)
  (hu:u∉({a,b,c}:Finset (Fin n)))
  (hv:v∉({u,a,b,c}:Finset (Fin n))):
  C.get a b hab≠C.get b c hbc:=by
 let S:Finset (Fin n):={a,b,c}
 have hS:S.card<=10:=by
  have hthree:({a,b,c}:Finset (Fin n)).card<=3:=Finset.card_le_three
  dsimp [S]
  omega
 have hvS:v∉S:=by
  intro h
  apply hv
  change v∈({a,b,c}:Finset (Fin n)) at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
  tauto
 have huv:u≠v:=by
  intro h
  apply hv
  simp [h]
 obtain ⟨r,s,hvr,hrs,hsu,hrS,hsS,hru,hsv⟩:=
  hrobust v u huv.symm S hS hvS hu
 let path:Fin 7->Fin n:=![u,a,b,c,v,r,s]
 have hpath:Function.Injective path:=by
  intro i j hij
  fin_cases i<;> fin_cases j<;> simp_all [path,S]
 have hcycle:∀ i:Fin 7,G.Adj (path i) (path (i+1)):=by
  intro i
  fin_cases i<;> simp [path,hua,hab,hbc,hcv,hvr,hrs,hsu]
 have hcolors:=hC path hpath hcycle
 have h12:C.get (path 1) (path (1+1)) (hcycle 1)≠
   C.get (path 2) (path (2+1)) (hcycle 2):=
  hcolors.ne (by decide)
 exact h12
theorem eN {n:ℕ} (G:SimpleGraph (Fin n))
  (v:Fin n) (S:Finset (Fin n)) (h:S.card< G.degree v):
  ∃ w:Fin n,G.Adj v w/\w∉S:=by
 change S.card< (G.neighborFinset v).card at h
 obtain ⟨w,hw,hwS⟩:=
  Finset.exists_mem_notMem_of_card_lt_card h
 exact ⟨w,(G.mem_neighborFinset v w).mp hw,hwS⟩
theorem aK {n k:ℕ}
  (G:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin k))
  (hC:ab 7 G C)
  (hrobust:aX G)
  (hdegree:∀ v:Fin n,5<=G.degree v)
  {a b c:Fin n} (hab:G.Adj a b) (hbc:G.Adj b c)
  (hac:a≠c):
  C.get a b hab≠C.get b c hbc:=by
 have hthree:({a,b,c}:Finset (Fin n)).card<=3:=Finset.card_le_three
 have ha:({a,b,c}:Finset (Fin n)).card< G.degree a:=by
  have:=hdegree a
  omega
 obtain ⟨u,hau,hu⟩:=eN G a {a,b,c} ha
 have hfour:({u,a,b,c}:Finset (Fin n)).card<=4:=Finset.card_le_four
 have hc:({u,a,b,c}:Finset (Fin n)).card< G.degree c:=by
  have:=hdegree c
  omega
 obtain ⟨v,hcv,hv⟩:=eN G c {u,a,b,c} hc
 exact e6 G C hC hrobust
  (G.symm.symm a u hau) hab hbc hcv hac hu hv
theorem f9 {n k:ℕ}
  (G:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin k))
  (hC:ab 7 G C)
  (hrobust:aX G)
  (hdegree:∀ v:Fin n,5<=G.degree v)
  {p x y z w:Fin n}
  (hxy:G.Adj x y) (hzw:G.Adj z w)
  (hxp:G.Adj x p) (hzp:G.Adj z p)
  (hpy:p≠y) (hpw:p≠w)
  (hneq:s(x,y)≠s(z,w)):
  C.get x y hxy≠C.get z w hzw:=by
 by_cases hxz:x=z
 ·subst z
  have hyw:y≠w:=by
   intro h
   exact hneq (by simp [h])
  have hyx:G.Adj y x:=G.symm.symm x y hxy
  have h:=aK G C hC hrobust
   hdegree hyx hzw hyw
  rw [C.get_comm x y hyx] at h
  exact h
 by_cases hxw:x=w
 ·subst w
  have hyz:y≠z:=by
   intro h
   exact hneq (by simp [h,Sym2.eq_swap])
  have hyx:G.Adj y x:=G.symm.symm x y hxy
  have hxzz:G.Adj x z:=G.symm.symm z x hzw
  have h:=aK G C hC hrobust
   hdegree hyx hxzz hyz
  rw [C.get_comm x y hyx] at h
  rw [C.get_comm z x hxzz] at h
  exact h
 by_cases hyz:y=z
 ·subst z
  have hxw:x≠w:=by
   intro h
   exact hneq (by simp [h,Sym2.eq_swap])
  exact aK G C hC hrobust
   hdegree hxy hzw hxw
 by_cases hyw:y=w
 ·subst w
  have hxz:x≠z:=by
   intro h
   exact hneq (by simp [h])
  have hyzz:G.Adj y z:=G.symm.symm z y hzw
  have h:=aK G C hC hrobust
   hdegree hxy hyzz hxz
  rw [C.get_comm z y hyzz] at h
  exact h
 exact c7 G C hC hrobust
  hxy hzw hxp (G.symm.symm z p hzp) hpy hpw hxz hxw hyz hyw
def nb {n:ℕ} (G:SimpleGraph (Fin n)) (p:Fin n):Set G.edgeSet:=
 {e | ∃ (x y:Fin n) (hxy:G.Adj x y),
  e=⟨s(x,y),hxy⟩/\G.Adj x p/\y≠p}
theorem eP {n k:ℕ}
  (G:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin k))
  (hC:ab 7 G C)
  (hrobust:aX G)
  (hdegree:∀ v:Fin n,5<=G.degree v) (p:Fin n):
  Set.InjOn C (nb G p):=by
 intro e he f hf hcolor
 obtain ⟨x,y,hxy,rfl,hxp,hyp⟩:=he
 obtain ⟨z,w,hzw,rfl,hzp,hwp⟩:=hf
 by_contra hneq
 have htypes:s(x,y)≠s(z,w):=by
  intro h
  exact hneq (Subtype.ext h)
 exact (f9 G C hC hrobust hdegree
  hxy hzw hxp hzp hyp.symm hwp.symm htypes) hcolor
def ft {n:ℕ} (G:SimpleGraph (Fin n)) (p:Fin n):
  SimpleGraph (Fin n) where
 Adj u v:=G.Adj u v/\u≠p/\v≠p/\(G.Adj u p\/G.Adj v p)
 symm.symm u v h:=by
  exact ⟨G.symm.symm u v h.1,h.2.2.1,h.2.1,h.2.2.2.symm⟩
 loopless.irrefl u h:=by
  exact G.irrefl h.1
theorem nk {n:ℕ} (G:SimpleGraph (Fin n)) (p:Fin n):
  ft G p<=G:=by
 intro u v h
 exact h.1
theorem kb {n:ℕ} (G:SimpleGraph (Fin n))
  (p x:Fin n) (hx:x∈G.neighborFinset p):
  (ft G p).degree x+1=G.degree x:=by
 have hpx:G.Adj p x:=(G.mem_neighborFinset p x).mp hx
 have hxp:G.Adj x p:=G.symm.symm p x hpx
 have hxne:x≠p:=hxp.ne
 have hneighbor:
   (ft G p).neighborFinset x=G.neighborFinset x \ {p}:=by
  ext y
  simp only [SimpleGraph.mem_neighborFinset,Finset.mem_sdiff,
   Finset.mem_singleton]
  change (G.Adj x y/\x≠p/\y≠p/\(G.Adj x p\/G.Adj y p))↔
   G.Adj x y/\y≠p
  constructor
  ·intro h
   exact ⟨h.1,h.2.2.1⟩
  ·intro h
   exact ⟨h.1,hxne,h.2,Or.inl hxp⟩
 have hpN:p∈G.neighborFinset x:=(G.mem_neighborFinset x p).mpr hxp
 change ((ft G p).neighborFinset x).card+1=
  (G.neighborFinset x).card
 rw [hneighbor,Finset.sdiff_singleton_eq_erase]
 exact Finset.card_erase_add_one hpN
theorem jp {n:ℕ} (G:SimpleGraph (Fin n))
  (p:Fin n) (δ:ℕ) (hmin:∀ v:Fin n,δ<=G.degree v):
  (G.neighborFinset p).card*δ<=
   2*(ft G p).edgeFinset.card+(G.neighborFinset p).card:=by
 let H:=ft G p
 let N:=G.neighborFinset p
 have hsum:(∑ x∈N,H.degree x)+N.card=∑ x∈N,G.degree x:=by
  calc
   (∑ x∈N,H.degree x)+N.card=∑ x∈N,(H.degree x+1):=by
    simp [Finset.sum_add_distrib]
   _=∑ x∈N,G.degree x:=by
    apply Finset.sum_congr rfl
    intro x hx
    exact kb G p x hx
 have hlow:N.card*δ<=∑ x∈N,G.degree x:=by
  calc
   N.card*δ=∑ x∈N,δ:=by simp
   _<=∑ x∈N,G.degree x:=by
    apply Finset.sum_le_sum
    intro x hx
    exact hmin x
 have hsub:(∑ x∈N,H.degree x)<=∑ x:Fin n,H.degree x:=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have htotal:(∑ x:Fin n,H.degree x)=2*H.edgeFinset.card:=
  H.sum_degrees_eq_twice_card_edges
 change N.card*δ<=2*H.edgeFinset.card+N.card
 omega
theorem e2 {n k:ℕ}
  (G:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin k))
  (hC:ab 7 G C)
  (hrobust:aX G)
  (hdegree:∀ v:Fin n,5<=G.degree v) (p:Fin n):
  (ft G p).edgeFinset.card<=k:=by
 let H:=ft G p
 have hsub:H.edgeSet⊆G.edgeSet:=
  SimpleGraph.edgeSet_mono (nk G p)
 let f:H.edgeSet->G.edgeSet:=fun e=> ⟨e.val,hsub e.property⟩
 have hfmarked (e:H.edgeSet):f e∈nb G p:=by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ u v=>
   have hH:H.Adj u v:=(H.mem_edgeSet).mp he
   change G.Adj u v/\u≠p/\v≠p/\
    (G.Adj u p\/G.Adj v p) at hH
   rcases hH with ⟨huv,hup,hvp,hN⟩
   rcases hN with huN | hvN
   ·refine ⟨u,v,huv,?_,huN,hvp⟩
    apply Subtype.ext
    rfl
   ·refine ⟨v,u,G.symm.symm u v huv,?_,hvN,hup⟩
    apply Subtype.ext
    exact Sym2.eq_swap
 have hinj:Function.Injective (fun e:H.edgeSet=> C (f e)):=by
  intro e e' hcolor
  have hbase:=(eP
   G C hC hrobust hdegree p) (hfmarked e) (hfmarked e') hcolor
  have hval:e.val=e'.val:=
   congrArg (fun q:G.edgeSet=> q.val) hbase
  exact Subtype.ext hval
 have hcard:Fintype.card H.edgeSet<=k:=by
  simpa using Fintype.card_le_of_injective
   (fun e:H.edgeSet=> C (f e)) hinj
 simpa only [SimpleGraph.card_edgeSet] using hcard
theorem mm {n k:ℕ}
  (G:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin k))
  (hC:ab 7 G C)
  (hrobust:aX G)
  (hdegree:∀ v:Fin n,5<=G.degree v)
  (p:Fin n) (δ:ℕ) (hmin:∀ v:Fin n,δ<=G.degree v):
  (G.neighborFinset p).card*δ<=2*k+(G.neighborFinset p).card:=by
 have hcount:=jp G p δ hmin
 have hcolors:=e2
  G C hC hrobust hdegree p
 omega
theorem l4 {n:ℕ} (G:SimpleGraph (Fin n))
  (p:Fin n) (hmax:∀ v:Fin n,G.degree v<=G.degree p)
  (hedges:n*n< 4*G.edgeFinset.card):
  n< 2*G.degree p:=by
 have hsum:(∑ v:Fin n,G.degree v)<=∑ _v:Fin n,G.degree p:=by
  apply Finset.sum_le_sum
  intro v hv
  exact hmax v
 have hdegree:2*G.edgeFinset.card<=n*G.degree p:=by
  simpa [G.sum_degrees_eq_twice_card_edges] using hsum
 have hprod:n*n< n*(2*G.degree p):=by
  calc
   n*n< 4*G.edgeFinset.card:=hedges
   _=2*(2*G.edgeFinset.card):=by ring
   _<=2*(n*G.degree p):=Nat.mul_le_mul_left 2 hdegree
   _=n*(2*G.degree p):=by ring
 by_contra h
 have hle:2*G.degree p<=n:=Nat.le_of_not_gt h
 have hprod':=Nat.mul_le_mul_left n hle
 omega
theorem iS {n k:ℕ}
  (G:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin k))
  (hC:ab 7 G C)
  (hrobust:aX G)
  (hdegree:∀ v:Fin n,5<=G.degree v)
  (p:Fin n) (hmax:∀ v:Fin n,G.degree v<=G.degree p)
  (hedges:n*n< 4*G.edgeFinset.card)
  (δ:ℕ) (hmin:∀ v:Fin n,δ<=G.degree v):
  n*δ<=4*k+2*n:=by
 let d:=(G.neighborFinset p).card
 have hanchor:=l4 G p hmax hedges
 have hbound:d<=n:=by
  simpa only [d,Finset.card_univ,Fintype.card_fin] using
   (Finset.card_le_card (Finset.subset_univ (G.neighborFinset p)))
 have hbase:=mm G C hC hrobust hdegree p δ hmin
 change n< 2*d at hanchor
 change d*δ<=2*k+d at hbase
 have hmul:n*δ<=2*(d*δ):=by
  calc
   n*δ<=(2*d)*δ:=Nat.mul_le_mul_right δ (le_of_lt hanchor)
   _=2*(d*δ):=by ring
 omega
end
end Erdos809.NearRegular
namespace Erdos809.NearRegular
noncomputable section
open Classical Finset
def d5 {n:ℕ} (G:SimpleGraph (Fin n)) (A:Finset (Fin n)):
  SimpleGraph (Fin n) where
 Adj u v:=G.Adj u v/\u∈A/\v∈A
 symm.symm u v h:=⟨G.symm.symm u v h.1,h.2.2,h.2.1⟩
 loopless.irrefl _ h:=G.irrefl h.1
theorem fC {n:ℕ} (G:SimpleGraph (Fin n))
  (A:Finset (Fin n)) (a:Fin n) (ha:a∈A):
  (d5 G A).neighborFinset a=G.neighborFinset a∩A:=by
 ext w
 simp only [SimpleGraph.mem_neighborFinset,Finset.mem_inter]
 change (G.Adj a w/\a∈A/\w∈A)↔G.Adj a w/\w∈A
 simp [ha]
theorem g8 {n:ℕ}
  (G:SimpleGraph (Fin n)) (x y:Fin n) (S:Finset (Fin n))
  (δ r:ℕ) (hmin:∀ v:Fin n,δ<=G.degree v)
  (hn:n<=2*δ+r)
  (hdisj:Disjoint (aa G x y S)
   (aa G y x S)):
  ((aa G x y S∪aa G y x S)ᶜ).card<=
   r+2*(S.card+1):=by
 let A:=aa G x y S
 let B:=aa G y x S
 have hA:δ<=A.card+S.card+1:=
  (hmin x).trans (bH G x y S)
 have hB:δ<=B.card+S.card+1:=
  (hmin y).trans (bH G y x S)
 have hUnion:(A∪B).card=A.card+B.card:=
  Finset.card_union_of_disjoint hdisj
 have hComp:(A∪B)ᶜ.card+(A∪B).card=n:=by
  simpa using Finset.card_compl_add_card (A∪B)
 change (A∪B)ᶜ.card<=r+2*(S.card+1)
 omega
theorem df {n:ℕ}
  (G:SimpleGraph (Fin n)) (x y:Fin n) (S:Finset (Fin n))
  (δ r:ℕ) (hmin:∀ v:Fin n,δ<=G.degree v)
  (hn:n<=2*δ+r)
  (hpath:¬ aw G x y S)
  (hdisj:Disjoint (aa G x y S)
   (aa G y x S))
  (a:Fin n) (ha:a∈aa G x y S):
  δ<=(d5 G (aa G x y S)).degree a+
   r+2*(S.card+1):=by
 let A:=aa G x y S
 let B:=aa G y x S
 let H:=d5 G A
 let C:=(A∪B)ᶜ
 have houtside:G.neighborFinset a \ A⊆C:=by
  intro w hw
  rcases Finset.mem_sdiff.mp hw with ⟨haw,hwA⟩
  have hwB:w∉B:=by
   intro hwB
   exact (bS G x y S hpath a ha w hwB)
    ((G.mem_neighborFinset a w).mp haw)
  apply Finset.mem_compl.mpr
  simp only [Finset.mem_union,not_or]
  exact ⟨hwA,hwB⟩
 have houtsideCard:(G.neighborFinset a \ A).card<=C.card:=
  Finset.card_le_card houtside
 have hC:C.card<=r+2*(S.card+1):=
  g8 G x y S δ r hmin hn hdisj
 have hsplit:=Finset.card_sdiff_add_card_inter (G.neighborFinset a) A
 have hinside:(G.neighborFinset a∩A).card=H.degree a:=by
  rw [←fC G A a ha]
  rfl
 change (G.neighborFinset a \ A).card+(G.neighborFinset a∩A).card=
  G.degree a at hsplit
 change δ<=H.degree a+r+2*(S.card+1)
 have hδ:=hmin a
 omega
theorem e5 {n:ℕ}
  (G:SimpleGraph (Fin n)) (x y:Fin n) (S:Finset (Fin n))
  (δ r:ℕ) (hmin:∀ v:Fin n,δ<=G.degree v)
  (hn:n<=2*δ+r)
  (hpath:¬ aw G x y S)
  (hdisj:Disjoint (aa G x y S)
   (aa G y x S))
  (a:Fin n) (ha:a∈aa G x y S):
  (aa G x y S).card<=
   (d5 G (aa G x y S)).degree a+
    2*r+3*(S.card+1):=by
 let A:=aa G x y S
 let B:=aa G y x S
 let f:=S.card+1
 have hB:δ<=B.card+f:=by
  have h:=(hmin y).trans (bH G y x S)
  simpa [f,B,Nat.add_assoc] using h
 have hUnion:(A∪B).card=A.card+B.card:=
  Finset.card_union_of_disjoint hdisj
 have hUnionLe:(A∪B).card<=n:=by
  have h:=Finset.card_le_card (Finset.subset_univ (A∪B))
  simpa using h
 have hInside:=df G x y S δ r
  hmin hn hpath hdisj a ha
 change δ<=(d5 G A).degree a+r+2*f at hInside
 change A.card<=(d5 G A).degree a+2*r+3*f
 omega
theorem g7 {n:ℕ}
  (G:SimpleGraph (Fin n)) (x y:Fin n) (S:Finset (Fin n))
  (δ r:ℕ) (hmin:∀ v:Fin n,δ<=G.degree v)
  (hn:n<=2*δ+r)
  (hpath:¬ aw G x y S)
  (hdisj:Disjoint (aa G x y S)
   (aa G y x S)):
  δ*δ<=2*(d5 G (aa G x y S)).edgeFinset.card+
   n*(r+3*(S.card+1)):=by
 let A:=aa G x y S
 let H:=d5 G A
 let f:=S.card+1
 have hA:δ<=A.card+f:=by
  have h:=(hmin x).trans (bH G x y S)
  simpa [f,A,Nat.add_assoc] using h
 have hpoint (a:Fin n) (ha:a∈A):
   δ<=H.degree a+(r+2*f):=by
  have h:=df G x y S δ r
   hmin hn hpath hdisj a ha
  simpa [H,A,f,Nat.add_assoc] using h
 have hsum:A.card*δ<=
   (∑ a∈A,H.degree a)+A.card*(r+2*f):=by
  have h:=Finset.sum_le_sum (s:=A) hpoint
  simpa [Finset.sum_add_distrib,mul_comm] using h
 have hsub:(∑ a∈A,H.degree a)<=∑ a:Fin n,H.degree a:=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have htotal:(∑ a:Fin n,H.degree a)=2*H.edgeFinset.card:=
  H.sum_degrees_eq_twice_card_edges
 have hbase:A.card*δ<=2*H.edgeFinset.card+A.card*(r+2*f):=by
  omega
 have hAcard:A.card<=n:=by
  have h:=Finset.card_le_card (Finset.subset_univ A)
  simpa using h
 have hδn:δ<=n:=by
  have h:=Finset.card_le_card (Finset.subset_univ (G.neighborFinset x))
  have hdeg:G.degree x<=n:=by simpa using h
  exact (hmin x).trans hdeg
 have hδ2:δ*δ<=(A.card+f)*δ:=Nat.mul_le_mul_right δ hA
 have hAerror:A.card*(r+2*f)<=n*(r+2*f):=
  Nat.mul_le_mul_right (r+2*f) hAcard
 have hferror:f*δ<=f*n:=Nat.mul_le_mul_left f hδn
 change δ*δ<=2*H.edgeFinset.card+n*(r+3*f)
 calc
  δ*δ<=(A.card+f)*δ:=hδ2
  _=A.card*δ+f*δ:=by ring
  _<=2*H.edgeFinset.card+n*(r+2*f)+f*n:=by omega
  _=2*H.edgeFinset.card+n*(r+3*f):=by ring
end
end Erdos809.NearRegular
namespace Erdos809.NearRegular
open Classical Finset
noncomputable section
def a1 {n:ℕ} (A:Finset (Fin n)):
  Fin A.card ↪ Fin n where
 toFun i:=(A.equivFin.symm i).val
 inj':=by
  intro i j h
  exact A.equivFin.symm.injective (Subtype.val_injective h)
@[simp] theorem inducedVertexEmbedding_apply {n:ℕ}
  (A:Finset (Fin n)) (i:Fin A.card):
  a1 A i=(A.equivFin.symm i).val:=rfl
@[simp] theorem inducedVertexEmbedding_mem {n:ℕ}
  (A:Finset (Fin n)) (i:Fin A.card):
  a1 A i∈A:=
 (A.equivFin.symm i).property
def inducedRelabelGraph {n:ℕ} (G:SimpleGraph (Fin n))
  (A:Finset (Fin n)):SimpleGraph (Fin A.card):=
 G.comap (a1 A)
@[simp] theorem inducedRelabelGraph_adj_iff {n:ℕ}
  (G:SimpleGraph (Fin n)) (A:Finset (Fin n))
  (i j:Fin A.card):
  (inducedRelabelGraph G A).Adj i j↔
   G.Adj (a1 A i) (a1 A j):=
 Iff.rfl
def inducedRelabelColoring {n:ℕ} {K:Type*}
  (G:SimpleGraph (Fin n)) (A:Finset (Fin n))
  (C:G.EdgeLabeling K):(inducedRelabelGraph G A).EdgeLabeling K:=by
 change (G.comap (a1 A:Fin A.card->Fin n)).EdgeLabeling K
 exact C.pullback (SimpleGraph.Embedding.comap (a1 A) G)
theorem everyCycleRainbow_inducedRelabel {n length:ℕ} [NeZero length] {K:Type*}
  (G:SimpleGraph (Fin n)) (A:Finset (Fin n))
  (C:G.EdgeLabeling K)
  (hRainbow:ab length G C):
  ab length (inducedRelabelGraph G A)
   (inducedRelabelColoring G A C):=by
 exact ds length (a1 A) G C hRainbow
theorem gy {n:ℕ}
  (G:SimpleGraph (Fin n)) (A:Finset (Fin n)):
  inducedRelabelGraph G A=
   (G.induce (A:Set (Fin n))).comap A.equivFin.symm:=by
 ext i j
 rfl
theorem inducedRelabelGraph_edgeFinset_card {n:ℕ}
  (G:SimpleGraph (Fin n)) (A:Finset (Fin n)):
  (inducedRelabelGraph G A).edgeFinset.card=
   (G.edgeFinset.filter (fun e=> e.toFinset⊆A)).card:=by
 classical
 calc
  (inducedRelabelGraph G A).edgeFinset.card=
    (G.induce (A:Set (Fin n))).edgeFinset.card:=by
   rw [gy]
   exact (SimpleGraph.Iso.comap A.equivFin.symm
    (G.induce (A:Set (Fin n)))).card_edgeFinset_eq
  _=(G.edgeFinset.filter (fun e=> e.toFinset⊆A)).card:=
   (G.card_filter_edgeFinset_toFinset_subset A).symm
theorem inducedRelabelGraph_degree {n:ℕ}
  (G:SimpleGraph (Fin n)) (A:Finset (Fin n)) (i:Fin A.card):
  (inducedRelabelGraph G A).degree i=
   (G.neighborFinset (a1 A i)∩A).card:=by
 classical
 change ((inducedRelabelGraph G A).neighborFinset i).card=
  (G.neighborFinset (a1 A i)∩A).card
 refine Finset.card_bij (fun j _=> a1 A j) ?_ ?_ ?_
 ·intro j hj
  exact Finset.mem_inter.mpr
   ⟨(G.mem_neighborFinset _ _).mpr
    ((inducedRelabelGraph_adj_iff G A i j).mp
     (((inducedRelabelGraph G A).mem_neighborFinset i j).mp hj)),
    inducedVertexEmbedding_mem A j⟩
 ·intro j _ j' _ heq
  exact (a1 A).injective heq
 ·intro w hw
  obtain ⟨hAdj,hwA⟩:=Finset.mem_inter.mp hw
  refine ⟨A.equivFin ⟨w,hwA⟩,?_,?_⟩
  ·apply ((inducedRelabelGraph G A).mem_neighborFinset i _).mpr
   simpa using (G.mem_neighborFinset _ _).mp hAdj
  ·simp
theorem ec {n:ℕ}
  (G:SimpleGraph (Fin n)) (A:Finset (Fin n)):
  (d5 G A).edgeFinset.card=
   (inducedRelabelGraph G A).edgeFinset.card:=by
 have hEdges:
   (d5 G A).edgeFinset=
    G.edgeFinset.filter (fun e=> e.toFinset⊆A):=by
  ext e
  induction e using Sym2.ind with
  | _ u v=>
   simp only [Finset.mem_filter,SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet]
   change (G.Adj u v/\u∈A/\v∈A)↔
    G.Adj u v/\(s(u,v)).toFinset⊆A
   simp [Sym2.toFinset_mk_eq,Finset.insert_subset_iff]
 rw [hEdges,inducedRelabelGraph_edgeFinset_card]
end
end Erdos809.NearRegular
namespace Erdos809.NearRegularExtraction
noncomputable section
open Classical
def cU (V:ℕ->ℝ) (j:ℕ):ℝ:=
 Real.sqrt (Real.sqrt (V j))
def ew (N:ℕ->ℕ) (V:ℕ->ℝ) (j:ℕ):ℕ:=
 Nat.ceil ((N j:ℝ)*cU V j)+1
def ny (N:ℕ->ℕ) (V:ℕ->ℝ) (j:ℕ):ℕ:=
 (N j-2*ew N V j)/2
theorem km (V:ℕ->ℝ) (j:ℕ):
  0<=cU V j:=by
 unfold cU
 exact Real.sqrt_nonneg _
theorem gC (V:ℕ->ℝ)
  (hV:Filter.Tendsto V Filter.atTop (nhds 0)):
  Filter.Tendsto (cU V) Filter.atTop (nhds 0):=by
 have hroot:Filter.Tendsto (fun j=> Real.sqrt (V j))
   Filter.atTop (nhds 0):=by
  simpa only [Function.comp_def,Real.sqrt_zero] using
   (Real.continuous_sqrt.tendsto 0).comp hV
 change Filter.Tendsto (fun j=> Real.sqrt (Real.sqrt (V j)))
  Filter.atTop (nhds 0)
 simpa only [Function.comp_def,Real.sqrt_zero] using
  (Real.continuous_sqrt.tendsto 0).comp hroot
theorem kY (V:ℕ->ℝ) (j:ℕ)
  (hV:0<=V j):(cU V j)^4=V j:=by
 unfold cU
 have hroot:0<=Real.sqrt (V j):=Real.sqrt_nonneg _
 calc
  (Real.sqrt (Real.sqrt (V j)))^4=
    ((Real.sqrt (Real.sqrt (V j)))^2)^2:=by ring
  _=(Real.sqrt (V j))^2:=by rw [Real.sq_sqrt hroot]
  _=V j:=Real.sq_sqrt hV
theorem jo (N:ℕ->ℕ) (V:ℕ->ℝ)
  (hN:Filter.Tendsto N Filter.atTop Filter.atTop)
  (hV:Filter.Tendsto V Filter.atTop (nhds 0)):
  Filter.Tendsto
   (fun j:ℕ=> (ew N V j:ℝ)/(N j:ℝ))
   Filter.atTop (nhds 0):=by
 have hscale:=gC V hV
 have hInv:Filter.Tendsto (fun j:ℕ=> ((N j:ℝ))⁻¹)
   Filter.atTop (nhds 0):=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
 have hupper:Filter.Tendsto
   (fun j:ℕ=> cU V j+2/(N j:ℝ))
   Filter.atTop (nhds 0):=by
  simpa [div_eq_mul_inv] using hscale.add (hInv.const_mul 2)
 apply squeeze_zero' ?_ ?_ hupper
 ·filter_upwards [hN.eventually (Filter.eventually_gt_atTop 0)] with j hj
  positivity
 ·filter_upwards [hN.eventually (Filter.eventually_gt_atTop 0)] with j hj
  have hNpos:(0:ℝ)< N j:=by exact_mod_cast hj
  have hN0:(N j:ℝ)≠0:=ne_of_gt hNpos
  have hscale0:=km V j
  have hceil:=Nat.ceil_lt_add_one
   (mul_nonneg (Nat.cast_nonneg (N j)) hscale0)
  have hgap:(ew N V j:ℝ)<=
    (N j:ℝ)*cU V j+2:=by
   unfold ew
   push_cast
   linarith
  apply (div_le_iff₀ hNpos).2
  calc
   (ew N V j:ℝ)<=(N j:ℝ)*cU V j+2:=hgap
   _=(cU V j+2/(N j:ℝ))*(N j:ℝ):=by
    field_simp
theorem kw (N:ℕ->ℕ) (V:ℕ->ℝ)
  (j:ℕ) (hV:0<=V j) (hscale:cU V j<=1):
  (N j:ℝ)^3*V j<=4*(ew N V j:ℝ)^3:=by
 let t:=cU V j
 have htnonneg:0<=t:=km V j
 have hVt:V j<=t^3:=by
  have hfour:t^4=V j:=kY V j hV
  have hmult:=mul_nonneg (sub_nonneg.mpr hscale) (pow_nonneg htnonneg 3)
  nlinarith
 have hNnonneg:(0:ℝ)<=N j:=Nat.cast_nonneg (N j)
 have htbound:(N j:ℝ)*t<=(ew N V j:ℝ):=by
  unfold ew
  have:=Nat.le_ceil ((N j:ℝ)*t)
  push_cast
  linarith
 have hmul:(N j:ℝ)^3*V j<=((N j:ℝ)*t)^3:=by
  calc
   (N j:ℝ)^3*V j<=(N j:ℝ)^3*t^3:=
    mul_le_mul_of_nonneg_left hVt (pow_nonneg hNnonneg 3)
   _=((N j:ℝ)*t)^3:=by ring
 have hcube:((N j:ℝ)*t)^3<=(ew N V j:ℝ)^3:=by
  gcongr
 have hgapnonneg:(0:ℝ)<=(ew N V j:ℝ)^3:=by positivity
 linarith
theorem gG
  (N gap δ:ℕ->ℕ)
  (hN:Filter.Tendsto N Filter.atTop Filter.atTop)
  (hgap:Filter.Tendsto
   (fun j:ℕ=> (gap j:ℝ)/(N j:ℝ)) Filter.atTop (nhds 0))
  (hupper:∀ᶠ j:ℕ in Filter.atTop,2*δ j<=N j)
  (hlower:∀ᶠ j:ℕ in Filter.atTop,
   N j<=2*δ j+10*gap j+1):
  Filter.Tendsto (fun j:ℕ=> (δ j:ℝ)/(N j:ℝ))
   Filter.atTop (nhds (1/2:ℝ)):=by
 have hInv:Filter.Tendsto (fun j:ℕ=> ((N j:ℝ))⁻¹)
   Filter.atTop (nhds 0):=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
 have herror:Filter.Tendsto
   (fun j:ℕ=> 5*((gap j:ℝ)/(N j:ℝ))+
    (1/2:ℝ)*((N j:ℝ)⁻¹)) Filter.atTop (nhds 0):=by
  simpa using (hgap.const_mul 5).add (hInv.const_mul (1/2:ℝ))
 have hlow:Filter.Tendsto
   (fun j:ℕ=> (1/2:ℝ)-
    (5*((gap j:ℝ)/(N j:ℝ))+
     (1/2:ℝ)*((N j:ℝ)⁻¹)))
   Filter.atTop (nhds (1/2:ℝ)):=by
  convert tendsto_const_nhds.sub herror using 1
  norm_num
 apply Filter.Tendsto.squeeze' hlow tendsto_const_nhds
 ·filter_upwards [hlower,hN.eventually (Filter.eventually_gt_atTop 0)]
   with j hjlow hj
  have hNpos:(0:ℝ)< N j:=by exact_mod_cast hj
  have hN0:(N j:ℝ)≠0:=ne_of_gt hNpos
  have hreal:(N j:ℝ)<=2*(δ j:ℝ)+10*(gap j:ℝ)+1:=by
   exact_mod_cast hjlow
  apply (le_div_iff₀ hNpos).2
  have heq:
    ((1/2:ℝ)-
     (5*((gap j:ℝ)/(N j:ℝ))+
      (1/2:ℝ)*((N j:ℝ)⁻¹)))*(N j:ℝ)=
     ((N j:ℝ)-10*(gap j:ℝ)-1)/2:=by
   field_simp
   ring
  rw [heq]
  linarith
 ·filter_upwards [hupper,hN.eventually (Filter.eventually_gt_atTop 0)]
   with j hjupper hj
  have hNpos:(0:ℝ)< N j:=by exact_mod_cast hj
  have hreal:2*(δ j:ℝ)<=N j:=by exact_mod_cast hjupper
  apply (div_le_iff₀ hNpos).2
  linarith
theorem variance_extraction_colored_sparse_asymptotic
  (φ:ℕ->ℕ) (hφ:StrictMono φ)
  (colors:ℕ->ℕ)
  (G:(j:ℕ)->SimpleGraph (Fin (φ j)))
  (C:(j:ℕ)->(G j).EdgeLabeling (Fin (colors j)))
  (hV:Filter.Tendsto (fun j=> graphDegreeVariance (G j))
   Filter.atTop (nhds 0))
  (hexact:∀ᶠ j:ℕ in Filter.atTop,
   (G j).edgeFinset.card=φ j*φ j/4+1)
  (hrainbow:∀ᶠ j:ℕ in Filter.atTop,
   ab 7 (G j) (C j)):
  ∃ (m δ r q:ℕ->ℕ) (H:(j:ℕ)->SimpleGraph (Fin (m j)))
   (D:(j:ℕ)->(H j).EdgeLabeling (Fin (colors j))),
   Filter.Tendsto (fun j:ℕ=> (m j:ℝ)/(φ j:ℝ))
    Filter.atTop (nhds 1)/\
   Filter.Tendsto (fun j:ℕ=> (δ j:ℝ)/(φ j:ℝ))
    Filter.atTop (nhds (1/2:ℝ))/\
   Filter.Tendsto (fun j:ℕ=> (r j:ℝ)/(φ j:ℝ))
    Filter.atTop (nhds 0)/\
   Filter.Tendsto (fun j:ℕ=> (q j:ℝ)/(φ j:ℝ)^2)
    Filter.atTop (nhds 0)/\
   ∀ᶠ j:ℕ in Filter.atTop,
    m j<=φ j/\
    m j*m j< 4*(H j).edgeFinset.card/\
    4*(H j).edgeFinset.card<=m j*m j+q j/\
    (∀ v:Fin (m j),δ j<=(H j).degree v)/\
    m j<=2*δ j+r j/\
    ab 7 (H j) (D j):=by
 let V:ℕ->ℝ:=fun j=> graphDegreeVariance (G j)
 let gap:ℕ->ℕ:=ew φ V
 let cutoff:ℕ->ℕ:=ny φ V
 have hN:Filter.Tendsto φ Filter.atTop Filter.atTop:=hφ.tendsto_atTop
 have hgap:Filter.Tendsto
   (fun j:ℕ=> (gap j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds 0):=jo φ V hN hV
 have hscale:∀ᶠ j:ℕ in Filter.atTop,cU V j<=1:=by
  have h:=(gC V hV).eventually_lt_const
   (by norm_num:(0:ℝ)< 1)
  exact h.mono (fun j hj=> le_of_lt hj)
 have hhalf:∀ᶠ j:ℕ in Filter.atTop,
   (gap j:ℝ)/(φ j:ℝ)< 1/2:=
  hgap.eventually_lt_const (by norm_num:(0:ℝ)< 1/2)
 let P:(j:ℕ)->Finset (Fin (φ j))->Prop:=fun j U=>
  U.card+(Finset.univ \ U).card=φ j/\
  (Finset.univ \ U).card<=4*gap j/\
  (∀ v:(U:Set (Fin (φ j))),
   cutoff j<=((G j).induce (U:Set (Fin (φ j)))).degree v+
    (Finset.univ \ U).card)/\
  U.card*U.card<
   4*((G j).induce (U:Set (Fin (φ j)))).edgeFinset.card
 have hPexists:∀ᶠ j:ℕ in Filter.atTop,
   ∃ U:Finset (Fin (φ j)),P j U:=by
  filter_upwards [hexact,hscale,hhalf,
    hN.eventually (Filter.eventually_gt_atTop 0)] with
    j hexact_j hscale_j hhalf_j hj
  have hgap_j:0< gap j:=by simp [gap,ew]
  have hNreal:(0:ℝ)< φ j:=by exact_mod_cast hj
  have htwogap:2*gap j<=φ j:=by
   have hratio:=(div_lt_iff₀ hNreal).mp hhalf_j
   have hratio':(2:ℝ)*(gap j:ℝ)< φ j:=by linarith
   exact_mod_cast (le_of_lt hratio')
  have hcutdef:cutoff j=(φ j-2*gap j)/2:=rfl
  have hcut:2*cutoff j+2*gap j<=φ j:=by
   rw [hcutdef]
   omega
  have hVnonneg:0<=V j:=by
   dsimp [V,graphDegreeVariance,degreeDeviationEnergy]
   positivity
  have hvar:(φ j:ℝ)^3*graphDegreeVariance (G j)<=
    4*(gap j:ℝ)^3:=
   kw φ V j hVnonneg hscale_j
  have hdense:φ j*φ j< 4*(G j).edgeFinset.card:=by omega
  exact fA (G j) hj hdense
   (cutoff j) (gap j) hgap_j hcut hvar
 let U:(j:ℕ)->Finset (Fin (φ j)):=fun j=>
  if h:∃ W:Finset (Fin (φ j)),P j W then Classical.choose h else ∅
 have hP:∀ᶠ j:ℕ in Filter.atTop,P j (U j):=by
  filter_upwards [hPexists] with j hj
  have hU:U j=Classical.choose hj:=dif_pos hj
  rw [hU]
  exact Classical.choose_spec hj
 have hgood:∀ᶠ j:ℕ in Filter.atTop,
   0< gap j/\
   2*cutoff j+2*gap j<=φ j/\
   φ j<=2*cutoff j+2*gap j+1:=by
  filter_upwards [hhalf,hN.eventually (Filter.eventually_gt_atTop 0)]
   with j hhalf_j hj
  have hNreal:(0:ℝ)< φ j:=by exact_mod_cast hj
  have htwogap:2*gap j<=φ j:=by
   have hratio:=(div_lt_iff₀ hNreal).mp hhalf_j
   have hratio':(2:ℝ)*(gap j:ℝ)< φ j:=by linarith
   exact_mod_cast (le_of_lt hratio')
  have hcutdef:cutoff j=(φ j-2*gap j)/2:=rfl
  refine ⟨by simp [gap,ew],?_,?_⟩
  ·rw [hcutdef];omega
  ·rw [hcutdef];omega
 let bad:ℕ->ℕ:=fun j=> (Finset.univ \ U j).card
 let m:ℕ->ℕ:=fun j=> (U j).card
 let δ:ℕ->ℕ:=fun j=> cutoff j-bad j
 let r:ℕ->ℕ:=fun j=> 6*gap j+1
 let q:ℕ->ℕ:=fun j=> 8*φ j*gap j+4
 let H:(j:ℕ)->SimpleGraph (Fin (m j)):=fun j=>
  NearRegular.inducedRelabelGraph (G j) (U j)
 let D:(j:ℕ)->(H j).EdgeLabeling (Fin (colors j)):=fun j=>
  NearRegular.inducedRelabelColoring (G j) (U j) (C j)
 have hupper:∀ᶠ j:ℕ in Filter.atTop,2*δ j<=φ j:=by
  filter_upwards [hgood] with j hj
  dsimp [δ]
  omega
 have hlower:∀ᶠ j:ℕ in Filter.atTop,
   φ j<=2*δ j+10*gap j+1:=by
  filter_upwards [hgood,hP] with j hj hp
  have hsub:cutoff j<=δ j+bad j:=by
   dsimp [δ]
   omega
  have hbad:bad j<=4*gap j:=hp.2.1
  omega
 have hδ:=gG φ gap δ hN hgap hupper hlower
 have hbadRatio:Filter.Tendsto
   (fun j:ℕ=> (bad j:ℝ)/(φ j:ℝ)) Filter.atTop (nhds 0):=by
  have hfour:Filter.Tendsto
    (fun j:ℕ=> 4*((gap j:ℝ)/(φ j:ℝ)))
    Filter.atTop (nhds 0):=by
   simpa using hgap.const_mul 4
  apply squeeze_zero' ?_ ?_ hfour
  ·filter_upwards [hN.eventually (Filter.eventually_gt_atTop 0)]
    with j hj
   positivity
  ·filter_upwards [hP,hN.eventually (Filter.eventually_gt_atTop 0)]
    with j hp hj
   have hNR:(0:ℝ)< φ j:=by exact_mod_cast hj
   have hb:(bad j:ℝ)<=4*(gap j:ℝ):=by
    exact_mod_cast hp.2.1
   calc
    (bad j:ℝ)/(φ j:ℝ)<=
      (4*(gap j:ℝ))/(φ j:ℝ):=
     div_le_div_of_nonneg_right hb hNR.le
    _=4*((gap j:ℝ)/(φ j:ℝ)):=by ring
 have hm:Filter.Tendsto
   (fun j:ℕ=> (m j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds 1):=by
  have heq:(fun j:ℕ=> (m j:ℝ)/(φ j:ℝ))=ᶠ[Filter.atTop]
    (fun j:ℕ=> 1-(bad j:ℝ)/(φ j:ℝ)):=by
   filter_upwards [hP,hN.eventually (Filter.eventually_gt_atTop 0)]
    with j hp hj
   have hNR:(0:ℝ)< φ j:=by exact_mod_cast hj
   have hN0:(φ j:ℝ)≠0:=ne_of_gt hNR
   have hsum:(m j:ℝ)+(bad j:ℝ)=φ j:=by
    exact_mod_cast hp.1
   field_simp
   linarith
  have hOne:Filter.Tendsto (fun _:ℕ=> (1:ℝ))
    Filter.atTop (nhds 1):=tendsto_const_nhds
  have hdiff:Filter.Tendsto
    (fun j:ℕ=> 1-(bad j:ℝ)/(φ j:ℝ))
    Filter.atTop (nhds 1):=by
   simpa using hOne.sub hbadRatio
  exact hdiff.congr' heq.symm
 have hInv:Filter.Tendsto (fun j:ℕ=> ((φ j:ℝ))⁻¹)
   Filter.atTop (nhds 0):=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
 have hr:Filter.Tendsto (fun j:ℕ=> (r j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds 0):=by
  have hsum:Filter.Tendsto
    (fun j:ℕ=> 6*((gap j:ℝ)/(φ j:ℝ))+((φ j:ℝ))⁻¹)
    Filter.atTop (nhds 0):=by
   simpa using (hgap.const_mul 6).add hInv
  convert hsum using 1
  ext j
  simp only [r,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv]
  ring
 have hq:Filter.Tendsto (fun j:ℕ=> (q j:ℝ)/(φ j:ℝ)^2)
   Filter.atTop (nhds 0):=by
  have hsum:Filter.Tendsto
    (fun j:ℕ=> 8*((gap j:ℝ)/(φ j:ℝ))+
     4*(((φ j:ℝ))⁻¹)^2)
    Filter.atTop (nhds 0):=by
   simpa using (hgap.const_mul 8).add ((hInv.pow 2).const_mul 4)
  apply hsum.congr'
  filter_upwards [hN.eventually (Filter.eventually_gt_atTop 0)] with j hj
  have hNR:(0:ℝ)< φ j:=by exact_mod_cast hj
  have hN0:(φ j:ℝ)≠0:=ne_of_gt hNR
  simp only [q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv]
  field_simp
 refine ⟨m,δ,r,q,H,D,hm,hδ,hr,hq,?_⟩
 filter_upwards [hP,hgood,hexact,hrainbow] with
  j hp hgood_j hexact_j hrainbow_j
 rcases hp with ⟨hcard_j,hbad_j,hdegree_j,hedge_j⟩
 rcases hgood_j with ⟨_,_,hnear_j⟩
 have hmle:m j<=φ j:=by
  dsimp [m,bad] at hcard_j ⊢
  omega
 have hEdgeEq:(H j).edgeFinset.card=
   ((G j).induce (U j:Set (Fin (φ j)))).edgeFinset.card:=by
  calc
   (H j).edgeFinset.card=
     ((G j).edgeFinset.filter (fun e=> e.toFinset⊆U j)).card:=
    NearRegular.inducedRelabelGraph_edgeFinset_card (G j) (U j)
   _=((G j).induce (U j:Set (Fin (φ j)))).edgeFinset.card:=
    (G j).card_filter_edgeFinset_toFinset_subset (U j)
 have hedge:m j*m j< 4*(H j).edgeFinset.card:=by
  rw [hEdgeEq]
  exact hedge_j
 have hdegree:∀ v:Fin (m j),δ j<=(H j).degree v:=by
  intro v
  let w:(U j:Set (Fin (φ j))):=(U j).equivFin.symm v
  have hcutdegree:=hdegree_j w
  have hEq:(H j).degree v=
    ((G j).induce (U j:Set (Fin (φ j)))).degree w:=by
   rw [NearRegular.inducedRelabelGraph_degree,
    dq]
   rfl
  rw [hEq]
  dsimp [δ,bad]
  omega
 have hsize:m j<=2*δ j+r j:=by
  have hsub:cutoff j<=δ j+bad j:=by
   dsimp [δ]
   omega
  dsimp [m,bad,r] at hcard_j hsub ⊢
  omega
 have hEdgeLe:(H j).edgeFinset.card<=(G j).edgeFinset.card:=by
  rw [NearRegular.inducedRelabelGraph_edgeFinset_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)
 have hOriginalUpper:4*(G j).edgeFinset.card<=φ j*φ j+4:=by
  omega
 have hSq:φ j*φ j<=m j*m j+2*φ j*bad j:=by
  have hnm:φ j=m j+bad j:=hcard_j.symm
  have hsquare:=congrArg (fun z:ℕ=> z*z) hnm
  have hproduct:=congrArg (fun z:ℕ=> z*bad j) hnm
  nlinarith
 have hmul:2*φ j*bad j<=8*φ j*gap j:=by
  have h:=Nat.mul_le_mul_left (2*φ j) hbad_j
  nlinarith
 have hEnvelope:4*(H j).edgeFinset.card<=m j*m j+q j:=by
  calc
   4*(H j).edgeFinset.card<=4*(G j).edgeFinset.card:=
    Nat.mul_le_mul_left 4 hEdgeLe
   _<=φ j*φ j+4:=hOriginalUpper
   _<=m j*m j+2*φ j*bad j+4:=by omega
   _<=m j*m j+8*φ j*gap j+4:=by omega
   _=m j*m j+q j:=by simp only [q];omega
 have hOn:ab 7 (G j) (C j):=hrainbow_j
 have hRainbow:ab 7 (H j) (D j):=
  NearRegular.everyCycleRainbow_inducedRelabel
   (G j) (U j) (C j) hOn
 exact ⟨hmle,hedge,hEnvelope,hdegree,hsize,hRainbow⟩
end
end Erdos809.NearRegularExtraction
namespace Erdos809.NearRegular
open Classical
theorem kJ {n:ℕ} (G:SimpleGraph (Fin n))
  (h:¬ aX G):
  ∃ (x y:Fin n) (S:Finset (Fin n)),
   x≠y/\S.card<=10/\x∉S/\y∉S/\
    ¬ aw G x y S:=by
 simp only [aX,not_forall] at h
 rcases h with ⟨x,y,hxy,S,hS,hxS,hyS,hpath⟩
 exact ⟨x,y,S,hxy,hS,hxS,hyS,hpath⟩
theorem fc {n:ℕ}
  (G:SimpleGraph (Fin n)) (x y:Fin n) (S:Finset (Fin n)):
  Disjoint (aa G x y S)
   (aa G y x S)\/
   ∃ z:Fin n,
    z∈aa G x y S/\
    z∈aa G y x S:=by
 by_cases hdisj:Disjoint (aa G x y S)
   (aa G y x S)
 ·exact Or.inl hdisj
 ·right
  by_contra! hnone
  apply hdisj
  apply Finset.disjoint_left.mpr
  intro z hzA hzB
  exact hnone z hzA hzB
theorem e9 {n:ℕ}
  (G:SimpleGraph (Fin n)):
  aX G\/
   ∃ (x y:Fin n) (S:Finset (Fin n)),
    x≠y/\S.card<=10/\x∉S/\y∉S/\
     ¬ aw G x y S/\
     (Disjoint (aa G x y S)
      (aa G y x S)\/
      ∃ z:Fin n,
       z∈aa G x y S/\
       z∈aa G y x S):=by
 by_cases hrobust:aX G
 ·exact Or.inl hrobust
 ·right
  obtain ⟨x,y,S,hxy,hS,hxS,hyS,hpath⟩:=
   kJ G hrobust
  exact ⟨x,y,S,hxy,hS,hxS,hyS,hpath,
   fc G x y S⟩
theorem eT {n:ℕ}
  (G:SimpleGraph (Fin n)):
  aX G\/
   (∃ (x y:Fin n) (S:Finset (Fin n)),
    S.card<=10/\¬ aw G x y S/\
     Disjoint (aa G x y S)
      (aa G y x S))\/
   (∃ (x y z:Fin n) (S:Finset (Fin n)),
    S.card<=10/\¬ aw G x y S/\
     z∈aa G x y S/\
     z∈aa G y x S):=by
 rcases e9 G with hrobust | hfailure
 ·exact Or.inl hrobust
 ·obtain ⟨x,y,S,-,hS,-,-,hpath,hcase⟩:=hfailure
  rcases hcase with hdisjoint | ⟨z,hzA,hzB⟩
  ·exact Or.inr (Or.inl ⟨x,y,S,hS,hpath,hdisjoint⟩)
  ·exact Or.inr (Or.inr ⟨x,y,z,S,hS,hpath,hzA,hzB⟩)
end Erdos809.NearRegular
namespace Erdos809.NearRegular
theorem fE
  (φ m colors:ℕ->ℕ)
  (G:(j:ℕ)->SimpleGraph (Fin (m j)))
  (hRobust:∀ ε:ℝ,0< ε->
   ∀ᶠ j:ℕ in Filter.atTop,
    aX (G j)->
     (1/8:ℝ)-ε<=(colors j:ℝ)/(φ j:ℝ)^2)
  (hDisjoint:∀ ε:ℝ,0< ε->
   ∀ᶠ j:ℕ in Filter.atTop,
    (∃ (x y:Fin (m j)) (S:Finset (Fin (m j))),
     S.card<=10/\¬ aw (G j) x y S/\
      Disjoint (aa (G j) x y S)
       (aa (G j) y x S))->
     (1/8:ℝ)-ε<=(colors j:ℝ)/(φ j:ℝ)^2)
  (hOverlap:∀ ε:ℝ,0< ε->
   ∀ᶠ j:ℕ in Filter.atTop,
    (∃ (x y z:Fin (m j)) (S:Finset (Fin (m j))),
     S.card<=10/\¬ aw (G j) x y S/\
      z∈aa (G j) x y S/\
      z∈aa (G j) y x S)->
     (1/8:ℝ)-ε<=(colors j:ℝ)/(φ j:ℝ)^2):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ j:ℕ in Filter.atTop,
    (1/8:ℝ)-ε<=(colors j:ℝ)/(φ j:ℝ)^2:=by
 intro ε hε
 filter_upwards [hRobust ε hε,hDisjoint ε hε,hOverlap ε hε] with
  j hR hD hO
 rcases eT (G j) with hcase | hcase | hcase
 ·exact hR hcase
 ·exact hD hcase
 ·exact hO hcase
end Erdos809.NearRegular
namespace Erdos809.NearRegular
noncomputable section
open Classical
theorem fS
  {N m k δ:ℕ} (hN:0< N)
  (hbound:m*δ<=4*k+2*m):
  (1/4:ℝ)*((m:ℝ)/(N:ℝ))*
    ((δ:ℝ)/(N:ℝ))-
   (1/2:ℝ)*((m:ℝ)/(N:ℝ))*
    ((N:ℝ)⁻¹)<=(k:ℝ)/(N:ℝ)^2:=by
 have hNpos:(0:ℝ)< N:=by exact_mod_cast hN
 have hN0:(N:ℝ)≠0:=ne_of_gt hNpos
 have hreal:(m:ℝ)*δ<=4*(k:ℝ)+2*m:=by
  exact_mod_cast hbound
 apply (le_div_iff₀ (pow_pos hNpos 2)).2
 have heq:
   ((1/4:ℝ)*((m:ℝ)/(N:ℝ))*
     ((δ:ℝ)/(N:ℝ))-
    (1/2:ℝ)*((m:ℝ)/(N:ℝ))*
     ((N:ℝ)⁻¹))*(N:ℝ)^2=
    ((m:ℝ)*δ-2*m)/4:=by
  field_simp
  ring
 rw [heq]
 linarith
theorem f7
  (φ m colors δ:ℕ->ℕ)
  (G:(j:ℕ)->SimpleGraph (Fin (m j)))
  (C:(j:ℕ)->(G j).EdgeLabeling (Fin (colors j)))
  (hφ:StrictMono φ)
  (hm:Filter.Tendsto (fun j:ℕ=> (m j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds (1:ℝ)))
  (hδ:Filter.Tendsto (fun j:ℕ=> (δ j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds (1/2:ℝ)))
  (hrainbow:∀ᶠ j:ℕ in Filter.atTop,
   ab 7 (G j) (C j))
  (hedges:∀ᶠ j:ℕ in Filter.atTop,
   m j*m j< 4*(G j).edgeFinset.card)
  (hmin:∀ᶠ j:ℕ in Filter.atTop,
   ∀ v:Fin (m j),δ j<=(G j).degree v):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ j:ℕ in Filter.atTop,
    aX (G j)->
     (1/8:ℝ)-ε<=(colors j:ℝ)/(φ j:ℝ)^2:=by
 have hφTop:Filter.Tendsto φ Filter.atTop Filter.atTop:=
  hφ.tendsto_atTop
 have hInv:Filter.Tendsto (fun j:ℕ=> ((φ j:ℝ))⁻¹)
   Filter.atTop (nhds 0):=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hφTop)
 have hLower:Filter.Tendsto
   (fun j:ℕ=>
    (1/4:ℝ)*((m j:ℝ)/(φ j:ℝ))*
      ((δ j:ℝ)/(φ j:ℝ))-
     (1/2:ℝ)*((m j:ℝ)/(φ j:ℝ))*
      ((φ j:ℝ)⁻¹))
   Filter.atTop (nhds (1/8:ℝ)):=by
  convert ((hm.const_mul (1/4:ℝ)).mul hδ).sub
   ((hm.const_mul (1/2:ℝ)).mul hInv) using 1
  norm_num
 intro ε hε
 have hnear:∀ᶠ j:ℕ in Filter.atTop,
   (1/8:ℝ)-ε<
    (1/4:ℝ)*((m j:ℝ)/(φ j:ℝ))*
      ((δ j:ℝ)/(φ j:ℝ))-
     (1/2:ℝ)*((m j:ℝ)/(φ j:ℝ))*
      ((φ j:ℝ)⁻¹):=
  hLower.eventually (eventually_gt_nhds (by linarith))
 have hquarter:∀ᶠ j:ℕ in Filter.atTop,
   (1/4:ℝ)< (δ j:ℝ)/(φ j:ℝ):=
  hδ.eventually (eventually_gt_nhds (by norm_num))
 have hmhalf:∀ᶠ j:ℕ in Filter.atTop,
   (1/2:ℝ)< (m j:ℝ)/(φ j:ℝ):=
  hm.eventually (eventually_gt_nhds (by norm_num))
 have horder:∀ᶠ j:ℕ in Filter.atTop,20<=φ j:=
  hφTop.eventually (Filter.eventually_ge_atTop 20)
 filter_upwards [hrainbow,hedges,hmin,hnear,hquarter,hmhalf,
  horder] with
   j hC hedge hmin_j hnear_j hquarter_j hmhalf_j hφ20 hpaths
 have hNpos:(0:ℝ)< φ j:=by
  exact_mod_cast (show 0< φ j by omega)
 have hδfive:5<=δ j:=by
  have hNreal:(20:ℝ)<=φ j:=by exact_mod_cast hφ20
  have hprod:=(lt_div_iff₀ hNpos).mp hquarter_j
  have hreal:(5:ℝ)<=(δ j:ℝ):=by linarith
  exact_mod_cast hreal
 have hdeg:∀ v:Fin (m j),5<=(G j).degree v:=by
  intro v
  exact le_trans hδfive (hmin_j v)
 have hmpos:0< m j:=by
  have hprod:=(lt_div_iff₀ hNpos).mp hmhalf_j
  have hreal:(0:ℝ)< m j:=by nlinarith
  exact_mod_cast hreal
 have hnonempty:(Finset.univ:Finset (Fin (m j))).Nonempty:=
  ⟨⟨0,hmpos⟩,Finset.mem_univ _⟩
 obtain ⟨p,-,hp⟩:=
  Finset.exists_max_image Finset.univ
   (fun v:Fin (m j)=> (G j).degree v) hnonempty
 have hmax:∀ v:Fin (m j),(G j).degree v<=(G j).degree p:=by
  intro v
  exact hp v (Finset.mem_univ v)
 have hfinite:=iS (G j) (C j)
  hC hpaths hdeg p hmax hedge (δ j) hmin_j
 exact le_trans (le_of_lt hnear_j)
  (fS (by omega) hfinite)
end
end Erdos809.NearRegular
namespace Erdos809.NearRegular
noncomputable section
open Classical Finset
theorem c6 {m t:ℕ}
  (H:SimpleGraph (Fin m))
  (hdegree:∀ v:Fin m,m<=H.degree v+t)
  {u v:Fin m} (F:Finset (Fin m))
  (hsize:F.card+2*t< m):
  ∃ w:Fin m,H.Adj u w/\H.Adj v w/\w∉F:=by
 let Nu:=H.neighborFinset u
 let Nv:=H.neighborFinset v
 have hcommon:(Nu∩Nv).card> F.card:=by
  by_contra h
  have hsmall:(Nu∩Nv).card<=F.card:=by omega
  have hsum:=Finset.card_union_add_card_inter Nu Nv
  have hunion:(Nu∪Nv).card<=m:=by
   have h:=Finset.card_le_card (Finset.subset_univ (Nu∪Nv))
   simpa using h
  have hu:=hdegree u
  have hv:=hdegree v
  change m<=Nu.card+t at hu
  change m<=Nv.card+t at hv
  omega
 obtain ⟨w,hw,hwF⟩:=Finset.exists_mem_notMem_of_card_lt_card hcommon
 rcases Finset.mem_inter.mp hw with ⟨huw,hvw⟩
 exact ⟨w,(H.mem_neighborFinset u w).mp huw,
  (H.mem_neighborFinset v w).mp hvw,hwF⟩
theorem jP {m t:ℕ}
  (H:SimpleGraph (Fin m))
  (hdegree:∀ v:Fin m,m<=H.degree v+t)
  (hlarge:2*t+13< m):
  aX H:=by
 intro u v huv S hS huS hvS
 let T:Finset (Fin m):=S∪{v}
 have hT:T.card<=11:=by
  have h:=Finset.card_union_le S ({v}:Finset (Fin m))
  simp only [Finset.card_singleton] at h
  change (S∪{v}:Finset (Fin m)).card<=11
  omega
 have hdeg:T.card< H.degree u:=by
  have hu:=hdegree u
  omega
 obtain ⟨a,hua,haT⟩:=eN H u T hdeg
 have haS:a∉S:=by
  intro ha
  exact haT (Finset.mem_union.mpr (Or.inl ha))
 have hav:a≠v:=by
  intro h
  exact haT (Finset.mem_union.mpr (Or.inr (by simp [h])))
 let F:Finset (Fin m):=S∪{u}
 have hF:F.card<=11:=by
  have h:=Finset.card_union_le S ({u}:Finset (Fin m))
  simp only [Finset.card_singleton] at h
  change (S∪{u}:Finset (Fin m)).card<=11
  omega
 have hsize:F.card+2*t< m:=by omega
 obtain ⟨b,hab,hvb,hbF⟩:=
  c6 H hdegree F hsize (u:=a) (v:=v)
 have hbS:b∉S:=by
  intro hb
  exact hbF (Finset.mem_union.mpr (Or.inl hb))
 have hbu:b≠u:=by
  intro h
  exact hbF (Finset.mem_union.mpr (Or.inr (by simp [h])))
 exact ⟨a,b,hua,hab,H.symm.symm v b hvb,
  haS,hbS,hav,hbu⟩
theorem kf {m t k:ℕ}
  (H:SimpleGraph (Fin m)) (C:H.EdgeLabeling (Fin k))
  (hRainbow:ab 7 H C)
  (hdegree:∀ v:Fin m,m<=H.degree v+t)
  (hlarge:2*t+13< m)
  {x y z w:Fin m} (hxy:H.Adj x y) (hzw:H.Adj z w)
  (hne:s(x,y)≠s(z,w)):
  C.get x y hxy≠C.get z w hzw:=by
 have hrobust:=jP H hdegree hlarge
 have hfive:∀ v:Fin m,5<=H.degree v:=by
  intro v
  have h:=hdegree v
  omega
 by_cases hxz:x=z
 ·subst z
  have hyw:y≠w:=by
   intro h
   exact hne (by simp [h])
  have hyx:H.Adj y x:=H.symm.symm x y hxy
  have h:=aK H C hRainbow hrobust
   hfive hyx hzw hyw
  rw [C.get_comm x y hyx] at h
  exact h
 by_cases hxw:x=w
 ·subst w
  have hyz:y≠z:=by
   intro h
   exact hne (by simp [h,Sym2.eq_swap])
  have hyx:H.Adj y x:=H.symm.symm x y hxy
  have hxzz:H.Adj x z:=H.symm.symm z x hzw
  have h:=aK H C hRainbow hrobust
   hfive hyx hxzz hyz
  rw [C.get_comm x y hyx] at h
  rw [C.get_comm z x hxzz] at h
  exact h
 by_cases hyz:y=z
 ·subst z
  have hxw:x≠w:=by
   intro h
   exact hne (by simp [h,Sym2.eq_swap])
  exact aK H C hRainbow hrobust
   hfive hxy hzw hxw
 by_cases hyw:y=w
 ·subst w
  have hxz:x≠z:=by
   intro h
   exact hne (by simp [h])
  have hyzz:H.Adj y z:=H.symm.symm z y hzw
  have h:=aK H C hRainbow hrobust
   hfive hxy hyzz hxz
  rw [C.get_comm z y hyzz] at h
  exact h
 let F:Finset (Fin m):={x,y,z,w}
 have hF:F.card<=4:=by
  exact Finset.card_le_four
 have hsize:F.card+2*t< m:=by omega
 obtain ⟨p,hxp,hzp,hpF⟩:=
  c6 H hdegree F hsize (u:=x) (v:=z)
 have hpy:p≠y:=by
  intro h
  exact hpF (by simp [F,h])
 have hpw:p≠w:=by
  intro h
  exact hpF (by simp [F,h])
 exact c7 H C hRainbow hrobust
  hxy hzw hxp (H.symm.symm z p hzp) hpy hpw hxz hxw hyz hyw
theorem jb {m t k:ℕ}
  (H:SimpleGraph (Fin m)) (C:H.EdgeLabeling (Fin k))
  (hRainbow:ab 7 H C)
  (hdegree:∀ v:Fin m,m<=H.degree v+t)
  (hlarge:2*t+13< m):
  Function.Injective C:=by
 intro e f hcolor
 rcases e with ⟨e,he⟩
 rcases f with ⟨f,hf⟩
 induction e using Sym2.ind with
 | _ x y=>
  induction f using Sym2.ind with
  | _ z w=>
   have hxy:H.Adj x y:=(H.mem_edgeSet).mp he
   have hzw:H.Adj z w:=(H.mem_edgeSet).mp hf
   by_contra hne
   have hneq:s(x,y)≠s(z,w):=by
    intro h
    exact hne (Subtype.ext h)
   exact (kf H C hRainbow hdegree hlarge
    hxy hzw hneq) hcolor
end
end Erdos809.NearRegular
namespace Erdos809.NearRegular
noncomputable section
open Classical
theorem iW {n colors:ℕ}
  (G:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin colors))
  (x y:Fin n) (S:Finset (Fin n)) (δ r:ℕ)
  (hRainbow:ab 7 G C)
  (hmin:∀ v:Fin n,δ<=G.degree v)
  (hn:n<=2*δ+r)
  (hpath:¬ aw G x y S)
  (hdisj:Disjoint (aa G x y S)
   (aa G y x S))
  (hlarge:2*(2*r+3*(S.card+1))+13<
   (aa G x y S).card):
  δ*δ<=2*colors+n*(r+3*(S.card+1)):=by
 let A:=aa G x y S
 let H:=inducedRelabelGraph G A
 let D:=inducedRelabelColoring G A C
 let t:=2*r+3*(S.card+1)
 have hdegree:∀ i:Fin A.card,A.card<=H.degree i+t:=by
  intro i
  let a:=a1 A i
  have ha:a∈A:=inducedVertexEmbedding_mem A i
  have hdense:=e5 G x y S δ r
   hmin hn hpath hdisj a ha
  have hEq:(d5 G A).degree a=H.degree i:=by
   rw [inducedRelabelGraph_degree]
   change ((d5 G A).neighborFinset a).card=
    (G.neighborFinset a∩A).card
   rw [fC G A a ha]
  change A.card<=H.degree i+t
  rw [←hEq]
  simpa [t,A,Nat.add_assoc] using hdense
 have hRainbowH:ab 7 H D:=
  everyCycleRainbow_inducedRelabel G A C hRainbow
 have hinj:Function.Injective D:=
  jb H D hRainbowH hdegree hlarge
 have hcard:H.edgeFinset.card<=colors:=by
  have h:=Fintype.card_le_of_injective D hinj
  simpa only [SimpleGraph.card_edgeSet,Fintype.card_fin] using h
 have hInducedCard:(d5 G A).edgeFinset.card<=colors:=by
  rw [ec]
  exact hcard
 have hcount:=g7 G x y S δ r
  hmin hn hpath hdisj
 change δ*δ<=2*(d5 G A).edgeFinset.card+
  n*(r+3*(S.card+1)) at hcount
 omega
end
end Erdos809.NearRegular
namespace Erdos809.NearRegular
noncomputable section
open Classical
theorem fi
  {N δ colors error:ℕ} (hN:0< N)
  (hbound:δ*δ<=2*colors+N*error):
  (1/2:ℝ)*((δ:ℝ)/(N:ℝ))^2-
   (1/2:ℝ)*((error:ℝ)/(N:ℝ))<=
    (colors:ℝ)/(N:ℝ)^2:=by
 have hpos:(0:ℝ)< N:=by exact_mod_cast hN
 have hreal:(δ:ℝ)*(δ:ℝ)<=
   2*(colors:ℝ)+(N:ℝ)*(error:ℝ):=by
  exact_mod_cast hbound
 apply (le_div_iff₀ (pow_pos hpos 2)).2
 have heq:
   ((1/2:ℝ)*((δ:ℝ)/(N:ℝ))^2-
    (1/2:ℝ)*((error:ℝ)/(N:ℝ)))*(N:ℝ)^2=
     ((δ:ℝ)^2-(N:ℝ)*(error:ℝ))/2:=by
  field_simp
 rw [heq]
 nlinarith
theorem fq
  (φ m colors:ℕ->ℕ)
  (hφ:StrictMono φ)
  (G:(j:ℕ)->SimpleGraph (Fin (m j)))
  (C:(j:ℕ)->(G j).EdgeLabeling (Fin (colors j)))
  (δ r:ℕ->ℕ)
  (hOrder:∀ᶠ j:ℕ in Filter.atTop,m j<=φ j)
  (hMin:∀ᶠ j:ℕ in Filter.atTop,
   ∀ v:Fin (m j),δ j<=(G j).degree v)
  (hHalf:∀ᶠ j:ℕ in Filter.atTop,m j<=2*δ j+r j)
  (hδ:Filter.Tendsto
   (fun j:ℕ=> (δ j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds (1/2:ℝ)))
  (hr:Filter.Tendsto
   (fun j:ℕ=> (r j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds 0))
  (hRainbow:∀ᶠ j:ℕ in Filter.atTop,
   ab 7 (G j) (C j)):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ j:ℕ in Filter.atTop,
    (∃ x y:Fin (m j),∃ S:Finset (Fin (m j)),
     S.card<=10/\
     ¬ aw (G j) x y S/\
     Disjoint (aa (G j) x y S)
      (aa (G j) y x S))->
     (1/8:ℝ)-ε<=(colors j:ℝ)/(φ j:ℝ)^2:=by
 have hφtop:Filter.Tendsto φ Filter.atTop Filter.atTop:=hφ.tendsto_atTop
 have hφpositive:∀ᶠ j:ℕ in Filter.atTop,0< φ j:=
  hφtop.eventually (Filter.eventually_gt_atTop 0)
 have hinv:Filter.Tendsto (fun j:ℕ=> (φ j:ℝ)⁻¹)
   Filter.atTop (nhds 0):=
  tendsto_inv_atTop_zero.comp
   (tendsto_natCast_atTop_atTop.comp hφtop)
 have hconst:Filter.Tendsto (fun j:ℕ=> (11:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds 0):=by
  simpa only [div_eq_mul_inv,mul_zero] using hinv.const_mul 11
 have hmarginLimit:Filter.Tendsto
   (fun j:ℕ=>
    (δ j:ℝ)/(φ j:ℝ)-
     4*((r j:ℝ)/(φ j:ℝ))-
     7*((11:ℝ)/(φ j:ℝ))-
     13*(φ j:ℝ)⁻¹)
   Filter.atTop (nhds (1/2:ℝ)):=by
  convert ((hδ.sub (hr.const_mul 4)).sub (hconst.const_mul 7)).sub
   (hinv.const_mul 13) using 1
  norm_num
 have hmarginPositive:∀ᶠ j:ℕ in Filter.atTop,
   0< (δ j:ℝ)/(φ j:ℝ)-
    4*((r j:ℝ)/(φ j:ℝ))-
    7*((11:ℝ)/(φ j:ℝ))-
    13*(φ j:ℝ)⁻¹:=
  hmarginLimit.eventually
   (eventually_gt_nhds (by norm_num:(0:ℝ)< 1/2))
 have hMargin:∀ᶠ j:ℕ in Filter.atTop,
   4*r j+7*11+13< δ j:=by
  filter_upwards [hmarginPositive,hφpositive] with j hpos hφj
  have hNpos:(0:ℝ)< φ j:=by exact_mod_cast hφj
  have hrewrite:
    (δ j:ℝ)/(φ j:ℝ)-
     4*((r j:ℝ)/(φ j:ℝ))-
     7*((11:ℝ)/(φ j:ℝ))-
     13*(φ j:ℝ)⁻¹=
    ((δ j:ℝ)-4*(r j:ℝ)-7*11-13)/(φ j:ℝ):=by
   field_simp
  rw [hrewrite] at hpos
  have hreal:4*(r j:ℝ)+7*11+13< (δ j:ℝ):=by
   have:=(div_pos_iff_of_pos_right hNpos).mp hpos
   linarith
  exact_mod_cast hreal
 have herror:Filter.Tendsto
   (fun j:ℕ=> ((r j+33:ℕ):ℝ)/(φ j:ℝ))
   Filter.atTop (nhds 0):=by
  convert hr.add (hinv.const_mul (33:ℝ)) using 1
  ·ext j
   simp only [Nat.cast_add,Nat.cast_ofNat,div_eq_mul_inv]
   ring_nf
  ·norm_num
 have hLower:Filter.Tendsto
   (fun j:ℕ=>
    (1/2:ℝ)*((δ j:ℝ)/(φ j:ℝ))^2-
     (1/2:ℝ)*(((r j+33:ℕ):ℝ)/(φ j:ℝ)))
   Filter.atTop (nhds (1/8:ℝ)):=by
  convert ((hδ.pow 2).const_mul (1/2:ℝ)).sub
   (herror.const_mul (1/2:ℝ)) using 1
  norm_num
 intro ε hε
 have hnear:∀ᶠ j:ℕ in Filter.atTop,
   (1/8:ℝ)-ε<
    (1/2:ℝ)*((δ j:ℝ)/(φ j:ℝ))^2-
     (1/2:ℝ)*(((r j+33:ℕ):ℝ)/(φ j:ℝ)):=
  hLower.eventually (eventually_gt_nhds (by linarith))
 filter_upwards [hOrder,hMin,hHalf,hRainbow,hMargin,
  hnear,hφpositive] with
   j horder hmin hhalf hRainbow_j hmargin hnear_j hφj hCase
 obtain ⟨x,y,S,hS,hPath,hDisjoint⟩:=hCase
 have hA:δ j<=
   (aa (G j) x y S).card+S.card+1:=by
  have h:=(hmin x).trans (bH (G j) x y S)
  omega
 have hLarge:
   2*(2*r j+3*(S.card+1))+13<
    (aa (G j) x y S).card:=by
  omega
 have hFinite:=iW (G j) (C j) x y S
  (δ j) (r j) hRainbow_j hmin hhalf hPath hDisjoint hLarge
 have hFiniteAmbient:
   δ j*δ j<=2*colors j+φ j*(r j+33):=by
  have herr:r j+3*(S.card+1)<=r j+33:=by omega
  have hmul1:=Nat.mul_le_mul_left (m j) herr
  have hmul2:=Nat.mul_le_mul_right (r j+33) horder
  change δ j*δ j<=
   2*colors j+m j*(r j+3*(S.card+1)) at hFinite
  omega
 exact (le_of_lt hnear_j).trans
  (fi hφj hFiniteAmbient)
end
end Erdos809.NearRegular
namespace Erdos809.NearRegular
noncomputable section
open Classical Finset
def bZ {n:ℕ} (G:SimpleGraph (Fin n))
  (A:Finset (Fin n)):Finset (Fin n × Fin n):=
 (A.product Aᶜ).filter (fun q=> G.Adj q.1 q.2)
theorem gd {n:ℕ}
  (G:SimpleGraph (Fin n)) (A:Finset (Fin n)):
  (bZ G A).card=
   ∑ x∈A,(G.neighborFinset x \ A).card:=by
 classical
 let P:=bZ G A
 have hfiber (x:Fin n) (hx:x∈A):
   (P.filter (fun q=> q.1=x)).card=
    (G.neighborFinset x \ A).card:=by
  apply Finset.card_bij (fun q _=> q.2) ?_ ?_ ?_
  ·intro q hq
   rcases Finset.mem_filter.mp hq with ⟨hqP,hqx⟩
   rcases Finset.mem_filter.mp hqP with ⟨hqprod,hAdj⟩
   rcases Finset.mem_product.mp hqprod with ⟨_,hqcomp⟩
   apply Finset.mem_sdiff.mpr
   exact ⟨(G.mem_neighborFinset x q.2).mpr (by simpa [hqx] using hAdj),
    Finset.mem_compl.mp hqcomp⟩
  ·intro q hq r hr h
   have hqx:=(Finset.mem_filter.mp hq).2
   have hrx:=(Finset.mem_filter.mp hr).2
   exact Prod.ext (hqx.trans hrx.symm) h
  ·intro y hy
   rcases Finset.mem_sdiff.mp hy with ⟨hAdj,hyA⟩
   refine ⟨(x,y),?_,rfl⟩
   apply Finset.mem_filter.mpr
   constructor
   ·apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨hx,Finset.mem_compl.mpr hyA⟩,
     (G.mem_neighborFinset x y).mp hAdj⟩
   ·rfl
 have hsum:=Finset.sum_card_fiberwise_eq_card_filter P A Prod.fst
 have hP:P.filter (fun q=> q.1∈A)=P:=by
  apply Finset.filter_eq_self.mpr
  intro q hq
  exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
 rw [hP] at hsum
 rw [←hsum]
 apply Finset.sum_congr rfl
 intro x hx
 exact hfiber x hx
def a7 {n:ℕ} (G:SimpleGraph (Fin n))
  (A:Finset (Fin n)):Finset (Sym2 (Fin n)):=
 G.edgeFinset.filter (fun e=>
  ¬ ∃ u∈A,∃ v∉A,e=s(u,v))
theorem k9 {n:ℕ} (A:Finset (Fin n)):
  Set.InjOn (fun q:Fin n × Fin n=> s(q.1,q.2))
   ((A.product Aᶜ:Finset (Fin n × Fin n)):Set (Fin n × Fin n)):=by
 intro q hq r hr he
 rcases Finset.mem_product.mp hq with ⟨hqA,hqB⟩
 rcases Finset.mem_product.mp hr with ⟨hrA,hrB⟩
 rcases Sym2.eq_iff.mp he with h | h
 ·exact Prod.ext h.1 h.2
 ·exfalso
  have:q.1∈A:=hqA
  have:q.1∉A:=by
   rw [h.1]
   exact Finset.mem_compl.mp hrB
  contradiction
theorem b4 {n:ℕ}
  (G:SimpleGraph (Fin n)) (A:Finset (Fin n)):
  (bZ G A).card+(a7 G A).card=G.edgeFinset.card:=by
 classical
 let E:=G.edgeFinset.filter (fun e=> ∃ u∈A,∃ v∉A,e=s(u,v))
 have hE:E=(bZ G A).image (fun q=> s(q.1,q.2)):=by
  ext e
  constructor
  ·intro he
   rcases Finset.mem_filter.mp he with ⟨heG,u,hu,v,hv,rfl⟩
   apply Finset.mem_image.mpr
   refine ⟨(u,v),?_,rfl⟩
   exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hu,Finset.mem_compl.mpr hv⟩,by simpa using heG⟩
  ·intro he
   rcases Finset.mem_image.mp he with ⟨⟨u,v⟩,hq,rfl⟩
   rcases Finset.mem_filter.mp hq with ⟨hprod,huv⟩
   rcases Finset.mem_product.mp hprod with ⟨hu,hv⟩
   exact Finset.mem_filter.mpr
    ⟨by simpa using huv,u,hu,v,Finset.mem_compl.mp hv,rfl⟩
 have hcard:E.card=(bZ G A).card:=by
  rw [hE]
  apply Finset.card_image_iff.mpr
  intro q hq r hr he
  apply k9 A
  ·exact Finset.mem_product.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hq).1)
  ·exact Finset.mem_product.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hr).1)
  ·exact he
 have hsplit:=Finset.card_filter_add_card_filter_not
  (s:=G.edgeFinset)
  (fun e:Sym2 (Fin n)=> ∃ u∈A,∃ v∉A,e=s(u,v))
 change E.card+(a7 G A).card=G.edgeFinset.card at hsplit
 omega
theorem ga {n:ℕ}
  (G:SimpleGraph (Fin n)) (x y a:Fin n) (S:Finset (Fin n))
  (hpath:¬ aw G x y S)
  (ha:a∈aa G x y S):
  (G.neighborFinset a∩aa G x y S).card<=
   (aa G x y S \ aa G y x S).card:=
 Finset.card_le_card
  (e1 G x y a S hpath ha)
theorem lb {n:ℕ}
  (G:SimpleGraph (Fin n)) (x y:Fin n) (S:Finset (Fin n))
  (hpath:¬ aw G x y S)
  (δ:ℕ) (hmin:∀ v:Fin n,δ<=G.degree v):
  (aa G x y S).card*δ<=
   (bZ G (aa G x y S)).card+
   (aa G x y S).card*
    (aa G x y S \ aa G y x S).card:=by
 let A:=aa G x y S
 let B:=aa G y x S
 let t:=(A \ B).card
 have hpoint (a:Fin n) (ha:a∈A):
   δ<=(G.neighborFinset a \ A).card+t:=by
  have hdegree:=hmin a
  have hsplit:=Finset.card_sdiff_add_card_inter (G.neighborFinset a) A
  have hinside:=ga G x y a S hpath ha
  change (G.neighborFinset a \ A).card+(G.neighborFinset a∩A).card=
   G.degree a at hsplit
  change (G.neighborFinset a∩A).card<=t at hinside
  omega
 have hsum:=Finset.sum_le_sum (s:=A) hpoint
 have hcross:=gd G A
 change A.card*δ<=(bZ G A).card+A.card*t
 simpa [Finset.sum_add_distrib,hcross,mul_comm] using hsum
theorem jY {n:ℕ}
  (G:SimpleGraph (Fin n)) (x y:Fin n) (S:Finset (Fin n))
  (hpath:¬ aw G x y S)
  (δ:ℕ) (hmin:∀ v:Fin n,δ<=G.degree v):
  (a7 G (aa G x y S)).card+
   (aa G x y S).card*δ<=
    G.edgeFinset.card+
     (aa G x y S).card*
      (aa G x y S \ aa G y x S).card:=by
 have hcross:=lb G x y S hpath δ hmin
 have hsplit:=b4 G (aa G x y S)
 omega
theorem k0 {n:ℕ}
  (G:SimpleGraph (Fin n)) (x y z:Fin n) (S:Finset (Fin n))
  (hpath:¬ aw G x y S)
  (hzA:z∈aa G x y S)
  (hzB:z∈aa G y x S)
  (δ:ℕ) (hmin:∀ v:Fin n,δ<=G.degree v):
  (aa G x y S \ aa G y x S).card+
   2*δ<=n+S.card+1:=by
 have h:=iY G x y z S hpath hzA hzB
 have hy:=hmin y
 have hz:=hmin z
 simpa only [Fintype.card_fin] using
  (show (aa G x y S \ aa G y x S).card+
   2*δ<=Fintype.card (Fin n)+S.card+1 by omega)
theorem gp {n:ℕ}
  (G:SimpleGraph (Fin n)) (x y:Fin n) (S:Finset (Fin n))
  (δ:ℕ) (hmin:∀ v:Fin n,δ<=G.degree v):
  δ<=(aa G x y S).card+S.card+1:=by
 have h:=bH G x y S
 have hx:=hmin x
 omega
theorem bY {n:ℕ}
  (G:SimpleGraph (Fin n)) (x y z:Fin n) (S:Finset (Fin n))
  (hpath:¬ aw G x y S)
  (hzA:z∈aa G x y S)
  (hzB:z∈aa G y x S)
  (δ r q:ℕ) (hmin:∀ v:Fin n,δ<=G.degree v)
  (hhalf:n<=2*δ+r)
  (hedgeUpper:4*G.edgeFinset.card<=n*n+q):
  4*(a7 G (aa G x y S)).card<=
   q+8*n*(r+S.card+1):=by
 let A:=aa G x y S
 let B:=aa G y x S
 let m:=A.card
 let t:=(A \ B).card
 let f:=S.card+1
 let I:=(a7 G A).card
 let E:=G.edgeFinset.card
 have hm:m<=n:=by
  simpa only [m,Finset.card_univ,Fintype.card_fin] using
   (Finset.card_le_card (Finset.subset_univ A))
 have hdegreeX:G.degree x<=n:=by
  have h:=Finset.card_le_card (Finset.subset_univ (G.neighborFinset x))
  simpa only [SimpleGraph.card_neighborFinset_eq_degree,
   Finset.card_univ,Fintype.card_fin] using h
 have hd:δ<=n:=(hmin x).trans hdegreeX
 have hsize:δ<=m+f:=by
  have h:=gp G x y S δ hmin
  change δ<=m+S.card+1 at h
  dsimp [f]
  omega
 have ht:t<=r+f:=by
  have h:=k0 G x y z S hpath hzA hzB δ hmin
  change t+2*δ<=n+S.card+1 at h
  dsimp [f]
  omega
 have hraw:I+m*δ<=E+m*t:=by
  have h:=jY G x y S hpath δ hmin
  change I+m*δ<=E+m*t at h
  exact h
 have hmt:m*t<=n*(r+f):=Nat.mul_le_mul hm ht
 have hD:=Nat.mul_le_mul_right δ hsize
 have hfn:=Nat.mul_le_mul_left f hd
 have hN:=Nat.mul_le_mul_left n hhalf
 have hN':=Nat.mul_le_mul_left (2*δ) hhalf
 have hrδ:=Nat.mul_le_mul_left (2*r) hd
 have hquad:n*n<=4*δ*δ+3*n*r:=by
  nlinarith
 have hmd:n*n<=4*m*δ+4*f*n+3*n*r:=by
  nlinarith
 change 4*I<=q+8*n*(r+f)
 change 4*E<=n*n+q at hedgeUpper
 nlinarith
end
end Erdos809.NearRegular
namespace Erdos809.NearRegular
noncomputable section
open Classical
end
end Erdos809.NearRegular
namespace Erdos809.NearRegular
open Classical Finset
noncomputable section
theorem bX {n:ℕ}
  (G:SimpleGraph (Fin n)):
  ∃ A:Finset (Fin n),
   (∀ B:Finset (Fin n),
    (bZ G B).card<=(bZ G A).card)/\
   (∀ B:Finset (Fin n),
    (a7 G A).card<=(a7 G B).card):=by
 classical
 obtain ⟨A,_,hmax⟩:=Finset.exists_max_image
  (univ:Finset (Finset (Fin n)))
  (fun S=> (bZ G S).card) (by simp)
 refine ⟨A,?_,?_⟩
 ·intro B
  exact hmax B (mem_univ B)
 ·intro B
  have hcross:=hmax B (mem_univ B)
  have hsplitA:=b4 G A
  have hsplitB:=b4 G B
  omega
end
end Erdos809.NearRegular
namespace Erdos809.NearRegular
noncomputable section
open Classical
def nC {n:ℕ} (G:SimpleGraph (Fin n)):Finset (Fin n):=
 Classical.choose (bX G)
theorem lW {n:ℕ} (G:SimpleGraph (Fin n))
  (B:Finset (Fin n)):
  (bZ G B).card<=(bZ G (nC G)).card:=
 (Classical.choose_spec (bX G)).1 B
theorem i1 {n:ℕ} (G:SimpleGraph (Fin n))
  (B:Finset (Fin n)):
  (a7 G (nC G)).card<=(a7 G B).card:=
 (Classical.choose_spec (bX G)).2 B
end
end Erdos809.NearRegular
namespace Erdos809
open Finset
def cr {a b:ℕ}:Fin a ⊕ Fin b->ℕ
 | .inl _=> b
 | .inr _=> a
noncomputable def bt {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b)):
  Fin a ⊕ Fin b->ℕ:=by
 classical
 exact fun
  | .inl x=> #((univ:Finset (Fin b)).filter fun y=> G.Adj (.inl x) (.inr y))
  | .inr y=> #((univ:Finset (Fin a)).filter fun x=> G.Adj (.inl x) (.inr y))
noncomputable def aJ {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b)):
  Fin a ⊕ Fin b->Fin a ⊕ Fin b->ℕ:=by
 classical
 exact fun
  | .inl x,.inl y=>
    #((univ:Finset (Fin b)).filter fun z=>
     G.Adj (.inl x) (.inr z)/\G.Adj (.inl y) (.inr z))
  | .inr x,.inr y=>
    #((univ:Finset (Fin a)).filter fun z=>
     G.Adj (.inl z) (.inr x)/\G.Adj (.inl z) (.inr y))
  | _,_=> 0
theorem gj {V:Type*} [DecidableEq V]
  (s t u:Finset V) (hs:s⊆u):
  #s<=#(s∩t)+#(u \ t):=by
 have hsplit:=Finset.card_inter_add_card_sdiff s t
 have hsub:=Finset.card_le_card
  (Finset.sdiff_subset_sdiff_left (u:=t) hs)
 omega
theorem ea {V:Type*} [DecidableEq V]
  (u:Finset V) (p q:V->Prop) [DecidablePred p] [DecidablePred q]:
  #(u.filter p)<=#(u.filter fun x=> p x/\q x)+
   #(u.filter fun x=> ¬ q x):=by
 classical
 have h:=gj (u.filter p) (u.filter q) u
  (Finset.filter_subset _ _)
 have hinter:(u.filter p)∩(u.filter q)=u.filter (fun x=> p x/\q x):=by
  ext x
  simp only [Finset.mem_inter,Finset.mem_filter]
  tauto
 have hmissing:u \ (u.filter q)=u.filter (fun x=> ¬ q x):=by
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_filter]
  tauto
 rw [hinter,hmissing] at h
 exact h
theorem dX {V:Type*} [DecidableEq V]
  (T U:Finset V) (hTU:T⊆U) (p:V->Prop) [DecidablePred p]:
  T.card<=(T.filter p).card+(U.filter fun x=> ¬ p x).card:=by
 have hpartition:=Finset.card_filter_add_card_filter_not (s:=T) p
 have hsub:T.filter (fun x=> ¬ p x)⊆U.filter (fun x=> ¬ p x):=by
  intro x hx
  exact Finset.mem_filter.mpr ⟨hTU (Finset.mem_filter.mp hx).1,
   (Finset.mem_filter.mp hx).2⟩
 have hcard:=Finset.card_le_card hsub
 omega
theorem ci {V:Type*} [DecidableEq V]
  (T U:Finset V) (hTU:T⊆U) (p q:V->Prop)
  [DecidablePred p] [DecidablePred q]:
  T.card<=(T.filter fun x=> p x/\q x).card+
   (U.filter fun x=> ¬ p x).card+(U.filter fun x=> ¬ q x).card:=by
 have hp:=dX T U hTU p
 have hq:=dX (T.filter p) U
  ((Finset.filter_subset _ _).trans hTU) q
 have hfilter:(T.filter p).filter q=T.filter (fun x=> p x/\q x):=by
  ext x
  simp only [Finset.mem_filter]
  tauto
 rw [hfilter] at hq
 omega
theorem dT {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (v:Fin a ⊕ Fin b):
  bt G v+af G v=cr v:=by
 classical
 cases v with
 | inl x=>
   simpa [bt,cr] using
    (Finset.card_filter_add_card_filter_not
     (s:=(univ:Finset (Fin b))) (fun y=> G.Adj (.inl x) (.inr y)))
 | inr y=>
   simpa [bt,cr] using
    (Finset.card_filter_add_card_filter_not
     (s:=(univ:Finset (Fin a))) (fun x=> G.Adj (.inl x) (.inr y)))
theorem di {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) {u v:Fin a ⊕ Fin b}
  (huv:(aI G).Adj u v):
  bt G u<=aJ G u v+af G v:=by
 classical
 cases u with
 | inl x=>
   cases v with
   | inl y=>
     simpa [bt,aJ] using
      (ea (univ:Finset (Fin b))
       (fun z=> G.Adj (.inl x) (.inr z))
       (fun z=> G.Adj (.inl y) (.inr z)))
   | inr y=>
     simp [aI] at huv
 | inr x=>
   cases v with
   | inl y=>
     simp [aI] at huv
   | inr y=>
     simpa [bt,aJ] using
      (ea (univ:Finset (Fin a))
       (fun z=> G.Adj (.inl z) (.inr x))
       (fun z=> G.Adj (.inl z) (.inr y)))
theorem cP {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) {u v:Fin a ⊕ Fin b}
  (huv:(aI G).Adj u v):
  cr u<=aJ G u v+
   af G u+af G v:=by
 classical
 cases u with
 | inl x=>
   cases v with
   | inl y=>
     simpa [cr,aJ] using
      (ci (univ:Finset (Fin b)) univ
       Finset.Subset.rfl
       (fun z=> G.Adj (.inl x) (.inr z))
       (fun z=> G.Adj (.inl y) (.inr z)))
   | inr y=>
     simp [aI] at huv
 | inr x=>
   cases v with
   | inl y=>
     simp [aI] at huv
   | inr y=>
     simpa [cr,aJ] using
      (ci (univ:Finset (Fin a)) univ
       Finset.Subset.rfl
       (fun z=> G.Adj (.inl z) (.inr x))
       (fun z=> G.Adj (.inl z) (.inr y)))
end Erdos809
namespace Erdos809
open Finset
theorem eq {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (x z:Fin a):
  b<=(aV G x z).card+
   af G (.inl x)+af G (.inl z):=by
 classical
 have h:=ci
  (univ:Finset (Fin b)) univ (Finset.Subset.rfl)
  (fun t=> G.Adj (.inl x) (.inr t))
  (fun t=> G.Adj (.inl z) (.inr t))
 simpa [aV,missingCrossDegree_inl] using h
theorem ep {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (S:Finset (Fin b)) (x:Fin a):
  S.card<=(cq G S x).card+af G (.inl x):=by
 classical
 have h:=dX S (univ:Finset (Fin b))
  (Finset.subset_univ S) (fun t=> G.Adj (.inl x) (.inr t))
 simpa [cq,missingCrossDegree_inl] using h
theorem dP {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (A:Finset (Fin a)) (y w:Fin b):
  A.card<=(bT G A y w).card+
   af G (.inr y)+af G (.inr w):=by
 classical
 have h:=ci A (univ:Finset (Fin a))
  (Finset.subset_univ A)
  (fun x=> G.Adj (.inl x) (.inr y))
  (fun x=> G.Adj (.inl x) (.inr w))
 simpa [bT,missingCrossDegree_inr] using h
theorem c1 {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (A:Finset (Fin a))
  (S:Finset (Fin b)) (κ:ℕ)
  (hb:2*κ+2< b) (hS:κ+2< S.card)
  (hA:2*κ+1< A.card)
  (hAx:∀ x∈A,af G (.inl x)<=κ)
  (hSy:∀ y∈S,af G (.inr y)<=κ):
  2< S.card/\
   (∀ x∈A,∀ z∈A,2< (aV G x z).card)/\
   (∀ x∈A,2< (cq G S x).card)/\
   (∀ y∈S,∀ w∈S,1< (bT G A y w).card):=by
 refine ⟨by omega,?_,?_,?_⟩
 ·intro x hx z hz
  have h:=eq G x z
  have hx':=hAx x hx
  have hz':=hAx z hz
  omega
 ·intro x hx
  have h:=ep G S x
  have hx':=hAx x hx
  omega
 ·intro y hy w hw
  have h:=dP G A y w
  have hy':=hSy y hy
  have hw':=hSy w hw
  omega
end Erdos809
namespace Erdos809
open Finset
variable {a b:ℕ}
theorem ka:
  Function.Injective
   (fun p:Fin a × Fin b=> s(Sum.inl p.1,Sum.inr p.2)):=by
 intro ⟨x,y⟩ ⟨z,w⟩ h
 rcases Sym2.eq_iff.mp h with h | h
 ·exact Prod.ext (Sum.inl_injective h.1) (Sum.inr_injective h.2)
 ·cases h.1
theorem cM
  (G:SimpleGraph (Fin a ⊕ Fin b)) (A:Finset (Fin a)) (S:Finset (Fin b))
  (u v:Fin a) (huv:G.Adj (.inl u) (.inl v))
  (huA:u∉A) (hvA:v∉A)
  (hS:∀ t∈S,G.Adj (.inl u) (.inr t)/\G.Adj (.inl v) (.inr t))
  (hScard:2< S.card)
  (hCommonRight:∀ x∈A,∀ z∈A,
   2< (aV G x z).card)
  (hRightDegree:∀ x∈A,2< (cq G S x).card)
  (hCommonLeft:∀ y∈S,∀ w∈S,
   1< (bT G A y w).card)
  (colors:ℕ) (C:G.EdgeLabeling (Fin colors))
  (hRainbow:ab 7 G C):
  (d4 G A S).card<=colors:=by
 classical
 let F:=d4 G A S
 have hAdj (p:{p//p∈F}):G.Adj (.inl p.1.1) (.inr p.1.2):=by
  exact (Finset.mem_filter.mp p.property).2
 let Φ:{p//p∈F}->Fin colors:=
  fun p=> C.get (.inl p.1.1) (.inr p.1.2) (hAdj p)
 have hInjective:Function.Injective Φ:=by
  intro p q hcolor
  by_contra hpq
  have hp:p.1∈A.product S:=(Finset.mem_filter.mp p.property).1
  have hq:q.1∈A.product S:=(Finset.mem_filter.mp q.property).1
  have hpA:p.1.1∈A:=(Finset.mem_product.mp hp).1
  have hpS:p.1.2∈S:=(Finset.mem_product.mp hp).2
  have hqA:q.1.1∈A:=(Finset.mem_product.mp hq).1
  have hqS:q.1.2∈S:=(Finset.mem_product.mp hq).2
  have hne:s(Sum.inl p.1.1,Sum.inr p.1.2)≠
    s(Sum.inl q.1.1,Sum.inr q.1.2):=by
   intro he
   exact hpq (Subtype.ext (ka he))
  have hcolors:=dS G A S u v huv huA hvA
   hS hScard hCommonRight hRightDegree hCommonLeft C hRainbow
   hpA hqA hpS hqS (hAdj p) (hAdj q) hne
  exact hcolors hcolor
 have hcard:=Fintype.card_le_of_injective Φ hInjective
 simpa [F] using hcard
theorem fT
  (G:SimpleGraph (Fin a ⊕ Fin b)) (A:Finset (Fin a)) (S:Finset (Fin b))
  (u v:Fin a) (huv:G.Adj (.inl u) (.inl v))
  (huA:u∉A) (hvA:v∉A)
  (hS:∀ t∈S,G.Adj (.inl u) (.inr t)/\G.Adj (.inl v) (.inr t))
  (hScard:2< S.card)
  (hCommonRight:∀ x∈A,∀ z∈A,
   2< (aV G x z).card)
  (hRightDegree:∀ x∈A,2< (cq G S x).card)
  (hCommonLeft:∀ y∈S,∀ w∈S,
   1< (bT G A y w).card)
  (colors:ℕ) (C:G.EdgeLabeling (Fin colors))
  (hRainbow:ab 7 G C):
  A.card*S.card<=colors+aj G:=by
 have hFamily:=cD G A S
 have hColors:=cM G A S u v huv
  huA hvA hS hScard hCommonRight hRightDegree hCommonLeft colors C hRainbow
 omega
theorem db
  (G:SimpleGraph (Fin a ⊕ Fin b)) (A:Finset (Fin a)) (S:Finset (Fin b))
  (u v:Fin a) (huv:G.Adj (.inl u) (.inl v))
  (huA:u∉A) (hvA:v∉A)
  (hCommon:∀ t∈S,G.Adj (.inl u) (.inr t)/\G.Adj (.inl v) (.inr t))
  (κ:ℕ) (hb:2*κ+2< b) (hS:κ+2< S.card)
  (hA:2*κ+1< A.card)
  (hAx:∀ x∈A,af G (.inl x)<=κ)
  (hSy:∀ y∈S,af G (.inr y)<=κ)
  (colors:ℕ) (C:G.EdgeLabeling (Fin colors))
  (hRainbow:ab 7 G C):
  A.card*S.card<=colors+aj G:=by
 obtain ⟨hScard,hRight,hDegree,hLeft⟩:=
  c1 G A S κ hb hS hA hAx hSy
 exact fT G A S u v huv huA hvA hCommon
  hScard hRight hDegree hLeft colors C hRainbow
end Erdos809
namespace Erdos809
open Finset
open Function
noncomputable def aN {V:Type*} (G:SimpleGraph V) (u v:V):ℕ:=by
 classical
 exact if G.Adj u v then 1 else 0
theorem kn {V:Type*} (G:SimpleGraph V) (u v:V):
  aN G u v=aN G v u:=by
 classical
 by_cases h:G.Adj u v
 ·have h':G.Adj v u:=(G.adj_comm u v).mp h
  simp [aN,h,h']
 ·have h':¬ G.Adj v u:=fun h'=> h ((G.adj_comm v u).mp h')
  simp [aN,h,h']
noncomputable def b1 (a b:ℕ):Finset (Fin a ⊕ Fin b):=by
 classical
 exact (univ:Finset (Fin a ⊕ Fin b)).filter fun v=>
  match v with
  | .inl _=> True
  | .inr _=> False
noncomputable def a0 {V:Type*} [Fintype V] [DecidableEq V]
  (G:SimpleGraph V) (S:Finset V):ℕ:=by
 classical
 exact ∑ u∈S,∑ w∈univ \ S,aN G u w
def cf {a b:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b)):Prop:=
 ∀ S:Finset (Fin a ⊕ Fin b),
  a0 G S<=a0 G (b1 a b)
theorem lu {V:Type*} [Fintype V] [DecidableEq V]
  (G:SimpleGraph V) (S:Finset V):
  a0 G (univ \ S)=a0 G S:=by
 classical
 have hcompl:(univ:Finset V) \ (univ \ S)=S:=by
  ext v
  simp
 simp only [a0,hcompl]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro v hv
 apply Finset.sum_congr rfl
 intro w hw
 exact (kn G v w).symm
theorem jW {V:Type*} [Fintype V] [DecidableEq V]
  (G:SimpleGraph V) (S:Finset V) (v:V) (hv:v∈S):
  a0 G (S.erase v)+
    (∑ w∈univ \ S,aN G v w)=
   a0 G S+
    (∑ w∈S,aN G v w):=by
 classical
 have hcomp:(univ:Finset V) \ (S.erase v)=insert v (univ \ S):=by
  ext w
  simp only [mem_sdiff,mem_univ,true_and,mem_erase,mem_insert]
  tauto
 have hvnot:v∉(univ:Finset V) \ S:=by simp [hv]
 have hS:a0 G S=
   (∑ u∈S.erase v,∑ w∈univ \ S,aN G u w)+
   (∑ w∈univ \ S,aN G v w):=by
  unfold a0
  rw [←S.sum_erase_add (fun u=>
   ∑ w∈univ \ S,aN G u w) hv]
 have hE:a0 G (S.erase v)=
   (∑ u∈S.erase v,aN G u v)+
   (∑ u∈S.erase v,∑ w∈univ \ S,aN G u w):=by
  unfold a0
  rw [hcomp]
  simp_rw [Finset.sum_insert hvnot]
  rw [Finset.sum_add_distrib]
 have hI:(∑ u∈S.erase v,aN G u v)=
   ∑ w∈S,aN G v w:=by
  rw [←S.sum_erase_add (fun w=> aN G v w) hv]
  have hloop:¬ G.Adj v v:=G.loopless.irrefl v
  simp only [aN,hloop,ite_false,add_zero]
  apply Finset.sum_congr rfl
  intro w hw
  exact kn G w v
 omega
theorem dF {V:Type*} [Fintype V] [DecidableEq V]
  (G:SimpleGraph V) (S:Finset V) (v:V) (hv:v∈S)
  (hmax:a0 G (S.erase v)<=a0 G S):
  (∑ w∈S,aN G v w)<=
   ∑ w∈univ \ S,aN G v w:=by
 have h:=jW G S v hv
 omega
theorem ii {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (hmax:cf G)
  (v:Fin a ⊕ Fin b) (hv:v∈b1 a b):
  (∑ w∈b1 a b,aN G v w)<=
   ∑ w∈univ \ b1 a b,aN G v w:=
 dF G (b1 a b) v hv (hmax _)
theorem g2 {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (hmax:cf G)
  (v:Fin a ⊕ Fin b) (hv:v∈univ \ b1 a b):
  (∑ w∈univ \ b1 a b,aN G v w)<=
   ∑ w∈b1 a b,aN G v w:=by
 classical
 have hflip:a0 G ((univ \ b1 a b).erase v)<=
   a0 G (univ \ b1 a b):=by
  rw [lu]
  exact hmax _
 have h:=dF
  G (univ \ b1 a b) v hv hflip
 have hcompl:(univ:Finset (Fin a ⊕ Fin b)) \ (univ \ b1 a b)=
   b1 a b:=by
  ext w
  simp
 simpa only [hcompl] using h
theorem lX (a b:ℕ):
  b1 a b=(univ:Finset (Fin a)).map Embedding.inl:=by
 classical
 ext v
 cases v<;> simp [b1]
theorem lA (a b:ℕ):
  (univ:Finset (Fin a ⊕ Fin b)) \ b1 a b=
   (univ:Finset (Fin b)).map Embedding.inr:=by
 classical
 ext v
 cases v<;> simp [b1]
theorem mI {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (i:Fin a):
  bQ G (.inl i)=
   ∑ w∈b1 a b,aN G (.inl i) w:=by
 classical
 have hset:((univ:Finset (Fin a ⊕ Fin b)).filter
   (fun w=> (aI G).Adj (.inl i) w))=
   ((univ:Finset (Fin a)).filter fun j=> G.Adj (.inl i) (.inl j)).map
    Embedding.inl:=by
  ext w
  cases w<;> simp [aI]
  grind [SimpleGraph.ne_of_adj]
 rw [lX]
 rw [Finset.sum_map]
 simp only [bQ,SimpleGraph.degree,
  SimpleGraph.neighborFinset_eq_filter,hset,Finset.card_map]
 simp [aN,Finset.sum_boole]
theorem mH {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (j:Fin b):
  bQ G (.inr j)=
   ∑ w∈(univ:Finset (Fin a ⊕ Fin b)) \ b1 a b,
    aN G (.inr j) w:=by
 classical
 have hset:((univ:Finset (Fin a ⊕ Fin b)).filter
   (fun w=> (aI G).Adj (.inr j) w))=
   ((univ:Finset (Fin b)).filter fun k=> G.Adj (.inr j) (.inr k)).map
    Embedding.inr:=by
  ext w
  cases w<;> simp [aI]
  grind [SimpleGraph.ne_of_adj]
 rw [lA]
 rw [Finset.sum_map]
 simp only [bQ,SimpleGraph.degree,
  SimpleGraph.neighborFinset_eq_filter,hset,Finset.card_map]
 simp [aN,Finset.sum_boole]
theorem nf {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (i:Fin a):
  bt G (.inl i)=
   ∑ w∈(univ:Finset (Fin a ⊕ Fin b)) \ b1 a b,
    aN G (.inl i) w:=by
 classical
 rw [lA,Finset.sum_map]
 simp [bt,aN,Finset.sum_boole]
theorem nd {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (j:Fin b):
  bt G (.inr j)=
   ∑ w∈b1 a b,aN G (.inr j) w:=by
 classical
 rw [lX,Finset.sum_map]
 simp [bt,aN,G.adj_comm,Finset.sum_boole]
theorem eI {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (hmax:cf G)
  (v:Fin a ⊕ Fin b):
  bQ G v<=bt G v:=by
 classical
 cases v with
 | inl i=>
   have hv:Sum.inl i∈b1 a b:=by simp [b1]
   simpa only [mI,nf] using
    ii G hmax (.inl i) hv
 | inr j=>
   have hv:Sum.inr j∈(univ:Finset (Fin a ⊕ Fin b)) \ b1 a b:=by
    simp [b1]
   simpa only [mH,nd] using
    g2 G hmax (.inr j) hv
end Erdos809
namespace Erdos809.NearBipartite
open Finset
noncomputable def aB {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (κ:ℕ):Finset (Fin a ⊕ Fin b):=by
 classical
 exact univ.filter (fun v=> κ< af G v)
theorem dr {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (κ:ℕ):
  (aB G κ).card*(κ+1)<=2*aj G:=by
 classical
 let X:=aB G κ
 have hpoint (v:Fin a ⊕ Fin b) (hv:v∈X):
   κ+1<=af G v:=by
  have:κ< af G v:=by
   simpa [X,aB] using hv
  omega
 have hsum:=Finset.sum_le_sum (s:=X) hpoint
 have hsubset:(∑ v∈X,af G v)<=
   ∑ v:Fin a ⊕ Fin b,af G v:=
  Finset.sum_le_sum_of_subset (Finset.subset_univ X)
 rw [cd] at hsubset
 simpa [X] using hsum.trans hsubset
noncomputable def eR {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (α κ:ℕ):Finset (Fin a ⊕ Fin b):=by
 classical
 exact univ.filter (fun v=> bt G v< α+κ)
noncomputable def gQ {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (α κ high:ℕ):
  Finset (Fin a ⊕ Fin b):=by
 classical
 exact univ.filter (fun v=>
  bt G v< α+κ\/high<=af G v)
theorem fH
  {a b α κ high δ r β:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b))
  (hSide:β<=a/\β<=b)
  (hExcess:aj G< ap G)
  (hLocalMax:∀ v,bQ G v<=bt G v)
  (hRare:(aB G κ).card<=r)
  (hLowOutside:α+2*κ<=β)
  (hCover:α+2*high<=β)
  (hLowGap:2*(α+κ)+δ<=β)
  (hHighAbove:κ< high)
  (hHighGap:r+δ<=high)
  (hSmall:r<=δ):
  ∃ u v,(aI G).Adj u v/\α<=aJ G u v:=by
 classical
 by_contra hNoGood
 have hBad (u v:Fin a ⊕ Fin b) (huv:(aI G).Adj u v):
   aJ G u v< α:=by
  by_contra h
  exact hNoGood ⟨u,v,huv,Nat.le_of_not_gt h⟩
 let X:=aB G κ
 let L:=eR G α κ
 let Z:=gQ G α κ high
 have hPart (v:Fin a ⊕ Fin b):β<=cr v:=by
  cases v with
  | inl _=> simpa [cr] using hSide.2
  | inr _=> simpa [cr] using hSide.1
 have hLsubset:L⊆X:=by
  intro v hv
  by_contra hnotX
  have hlow:bt G v< α+κ:=by
   simpa [L,eR] using hv
  have hmissing:af G v<=κ:=by
   have hnot:¬ κ< af G v:=by
    simpa [X,aB] using hnotX
   omega
  have hpartition:=dT G v
  have hpart:=hPart v
  omega
 have hZsubset:Z⊆X:=by
  intro v hv
  have hv':bt G v< α+κ\/high<=af G v:=by
   simpa [Z,gQ] using hv
  rcases hv' with hlow | hhigh
  ·exact hLsubset (by simpa [L,eR] using hlow)
  ·have hx:κ< af G v:=by omega
   simpa [X,aB] using hx
 have hInternalNeighborInX (v:Fin a ⊕ Fin b) (hv:v∉L):
   (aI G).neighborFinset v⊆X:=by
  intro w hw
  have hadj:(aI G).Adj v w:=by
   simpa only [SimpleGraph.mem_neighborFinset] using hw
  by_contra hnotX
  have hmissing:af G w<=κ:=by
   have hnot:¬ κ< af G w:=by
    simpa [X,aB] using hnotX
   omega
  have hnotLow:α+κ<=bt G v:=by
   have hnot:¬ bt G v< α+κ:=by
    simpa [L,eR] using hv
   omega
  have hcommon:=di G hadj
  have hbad:=hBad v w hadj
  omega
 have hInternalDegreeSmall (v:Fin a ⊕ Fin b) (hv:v∉L):
   bQ G v<=r:=by
  have hcard:=Finset.card_le_card (hInternalNeighborInX v hv)
  have hdegree:bQ G v<=X.card:=by
   simpa [bQ,SimpleGraph.card_neighborFinset_eq_degree] using hcard
  exact hdegree.trans hRare
 have hZcover:∀ u v,(aI G).Adj u v->u∈Z\/v∈Z:=by
  intro u v huv
  by_contra hnot
  have hnot':=not_or.mp hnot
  have hzu:¬ (bt G u< α+κ\/high<=af G u):=by
   simpa [Z,gQ] using hnot'.1
  have hzv:¬ (bt G v< α+κ\/high<=af G v):=by
   simpa [Z,gQ] using hnot'.2
  have hmu:af G u< high:=by omega
  have hmv:af G v< high:=by omega
  have hbound:=cP G huv
  have hpart:=hPart u
  have hbad:=hBad u v huv
  omega
 have hZgap:∀ z∈Z,bQ G z+δ<=af G z:=by
  intro z hz
  have hz':bt G z< α+κ\/high<=af G z:=by
   simpa [Z,gQ] using hz
  by_cases hlow:bt G z< α+κ
  ·have hpartition:=dT G z
   have hpart:=hPart z
   have hmax:=hLocalMax z
   omega
  ·have hhigh:high<=af G z:=by
    rcases hz' with h | h
    ·contradiction
    ·exact h
   have hnotL:z∉L:=by
    simpa [L,eR] using hlow
   have hsmallDegree:=hInternalDegreeSmall z hnotL
   omega
 have hZsmall:Z.card<=δ:=by
  have hsub:=Finset.card_le_card hZsubset
  have hXsmall:X.card<=r:=by simpa [X] using hRare
  exact hsub.trans (hXsmall.trans hSmall)
 have hcount:ap G<=aj G:=
  eh G Z δ hZcover hZgap hZsmall
 omega
theorem da
  {a b α κ high δ r β:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b))
  (hSide:β<=a/\β<=b)
  (hExcess:aj G< ap G)
  (hLocalMax:∀ v,bQ G v<=bt G v)
  (hSparse:2*aj G< (r+1)*(κ+1))
  (hLowOutside:α+2*κ<=β)
  (hCover:α+2*high<=β)
  (hLowGap:2*(α+κ)+δ<=β)
  (hHighAbove:κ< high)
  (hHighGap:r+δ<=high)
  (hSmall:r<=δ):
  ∃ u v,(aI G).Adj u v/\α<=aJ G u v:=by
 have hRare:(aB G κ).card<=r:=by
  by_contra h
  have hlarge:r+1<=(aB G κ).card:=by omega
  have hmul:=Nat.mul_le_mul_right (κ+1) hlarge
  have hbound:=dr G κ
  omega
 exact fH G hSide hExcess hLocalMax hRare
  hLowOutside hCover hLowGap hHighAbove hHighGap hSmall
theorem dh
  {a b α κ high δ r β:ℕ} (G:SimpleGraph (Fin a ⊕ Fin b))
  (hSide:β<=a/\β<=b)
  (hTuran:(a+b)*(a+b)/4< Nat.card G.edgeSet)
  (hMaximumCut:cf G)
  (hSparse:2*aj G< (r+1)*(κ+1))
  (hLowOutside:α+2*κ<=β)
  (hCover:α+2*high<=β)
  (hLowGap:2*(α+κ)+δ<=β)
  (hHighAbove:κ< high)
  (hHighGap:r+δ<=high)
  (hSmall:r<=δ):
  ∃ u v,(aI G).Adj u v/\α<=aJ G u v:=by
 apply da G hSide
  (a6 G hTuran)
  (fun v=> eI G hMaximumCut v)
  hSparse hLowOutside hCover hLowGap hHighAbove hHighGap hSmall
end Erdos809.NearBipartite
namespace Erdos809.NearBipartite
open Finset
theorem dQ {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (u v:Fin a):
  aJ G (.inl u) (.inl v)=
   (aV G u v).card:=by
 classical
 rfl
noncomputable def kh {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (κ:ℕ) (u v:Fin a):
  Finset (Fin b):=by
 classical
 exact (aV G u v).filter
  (fun y=> (Sum.inr y:Fin a ⊕ Fin b)∉aB G κ)
noncomputable def eL {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (κ:ℕ) (u v:Fin a):
  Finset (Fin a):=by
 classical
 exact (((univ:Finset (Fin a)).filter
  (fun x=> (Sum.inl x:Fin a ⊕ Fin b)∉aB G κ)).erase u).erase v
theorem i9 {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (κ:ℕ) (u v:Fin a):
  u∉eL G κ u v:=by
 classical
 simp [eL]
theorem iT {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (κ:ℕ) (u v:Fin a):
  v∉eL G κ u v:=by
 classical
 simp [eL]
theorem l1 {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (κ:ℕ) (u v:Fin a)
  {y:Fin b} (hy:y∈kh G κ u v):
  G.Adj (.inl u) (.inr y)/\G.Adj (.inl v) (.inr y):=by
 classical
 have hy':y∈aV G u v:=
  (Finset.mem_filter.mp (show y∈(aV G u v).filter _ from hy)).1
 exact (Finset.mem_filter.mp (show y∈(univ:Finset (Fin b)).filter _ from hy')).2
theorem lD {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (κ:ℕ) (u v:Fin a)
  {x:Fin a} (hx:x∈eL G κ u v):
  af G (.inl x)<=κ:=by
 classical
 have hnot:(Sum.inl x:Fin a ⊕ Fin b)∉aB G κ:=by
  simp only [eL,Finset.mem_erase,Finset.mem_filter,
   Finset.mem_univ,true_and] at hx
  exact hx.2.2
 have hbound:¬ κ< af G (.inl x):=by
  simpa [aB] using hnot
 omega
theorem li {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (κ:ℕ) (u v:Fin a)
  {y:Fin b} (hy:y∈kh G κ u v):
  af G (.inr y)<=κ:=by
 classical
 have hnot:(Sum.inr y:Fin a ⊕ Fin b)∉aB G κ:=
  (Finset.mem_filter.mp (show y∈(aV G u v).filter _ from hy)).2
 have hbound:¬ κ< af G (.inr y):=by
  simpa [aB] using hnot
 omega
theorem mN {a b:ℕ}
  (X:Finset (Fin a ⊕ Fin b)):
  ((univ:Finset (Fin a)).filter
   (fun x=> (Sum.inl x:Fin a ⊕ Fin b)∈X)).card<=X.card:=by
 classical
 apply Finset.card_le_card_of_injOn (fun x:Fin a=> (Sum.inl x:Fin a ⊕ Fin b))
 ·intro x hx
  exact (Finset.mem_filter.mp hx).2
 ·intro x _ y _ hxy
  exact Sum.inl_injective hxy
theorem mM {a b:ℕ}
  (X:Finset (Fin a ⊕ Fin b)) (T:Finset (Fin b)):
  (T.filter (fun y=> (Sum.inr y:Fin a ⊕ Fin b)∈X)).card<=X.card:=by
 classical
 apply Finset.card_le_card_of_injOn (fun y:Fin b=> (Sum.inr y:Fin a ⊕ Fin b))
 ·intro y hy
  exact (Finset.mem_filter.mp hy).2
 ·intro y _ w _ hyw
  exact Sum.inr_injective hyw
theorem fl {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (κ:ℕ) (u v:Fin a):
  a<=(eL G κ u v).card+(aB G κ).card+2:=by
 classical
 let X:=aB G κ
 let T:=(univ:Finset (Fin a)).filter
  (fun x=> (Sum.inl x:Fin a ⊕ Fin b)∉X)
 have hpart:=Finset.card_filter_add_card_filter_not
  (s:=(univ:Finset (Fin a)))
  (fun x=> (Sum.inl x:Fin a ⊕ Fin b)∉X)
 have hbad:((univ:Finset (Fin a)).filter
   (fun x=> (Sum.inl x:Fin a ⊕ Fin b)∈X)).card<=X.card:=
  mN X
 have hpart':T.card+((univ:Finset (Fin a)).filter
   (fun x=> (Sum.inl x:Fin a ⊕ Fin b)∈X)).card=a:=by
  simpa only [T,not_not,Finset.card_univ,Fintype.card_fin] using hpart
 have hT:a<=T.card+X.card:=by
  omega
 have hu:T.card<=(T.erase u).card+1:=by
  by_cases hmem:u∈T
  ·have h:=Finset.card_erase_add_one hmem
   omega
  ·rw [Finset.erase_eq_of_notMem hmem]
   omega
 have hv:(T.erase u).card<=((T.erase u).erase v).card+1:=by
  by_cases hmem:v∈T.erase u
  ·have h:=Finset.card_erase_add_one hmem
   omega
  ·rw [Finset.erase_eq_of_notMem hmem]
   omega
 have hA:eL G κ u v=(T.erase u).erase v:=rfl
 rw [hA]
 change a<=((T.erase u).erase v).card+X.card+2
 omega
theorem ed {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (κ:ℕ) (u v:Fin a):
  (aV G u v).card<=
   (kh G κ u v).card+(aB G κ).card:=by
 classical
 let X:=aB G κ
 let C:=aV G u v
 have hpart:=Finset.card_filter_add_card_filter_not (s:=C)
  (fun y=> (Sum.inr y:Fin a ⊕ Fin b)∉X)
 have hbad:(C.filter (fun y=> (Sum.inr y:Fin a ⊕ Fin b)∈X)).card<=
   X.card:=mM X C
 change C.card<=(C.filter (fun y=> (Sum.inr y:Fin a ⊕ Fin b)∉X)).card+X.card
 simp only [not_not] at hpart
 omega
end Erdos809.NearBipartite
namespace Erdos809.NearBipartite
theorem iE
  {a b α κ r leftLower rightLower colors:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b))
  (u v:Fin a) (huv:G.Adj (.inl u) (.inl v))
  (hCommon:α<=aJ G (.inl u) (.inl v))
  (hRare:(aB G κ).card<=r)
  (hb:2*κ+2< b)
  (hLeftConnect:2*κ+r+3< a)
  (hRightConnect:κ+r+2< α)
  (hLeftSize:leftLower+r+2<=a)
  (hRightSize:rightLower+r<=α)
  (C:G.EdgeLabeling (Fin colors))
  (hRainbow:ab 7 G C):
  leftLower*rightLower<=colors+aj G:=by
 let A:=eL G κ u v
 let S:=kh G κ u v
 have hA:a<=A.card+r+2:=by
  have h:=fl G κ u v
  change a<=A.card+(aB G κ).card+2 at h
  omega
 have hS:α<=S.card+r:=by
  have h:=ed G κ u v
  change (aV G u v).card<=
   S.card+(aB G κ).card at h
  rw [dQ] at hCommon
  omega
 have hAconnect:2*κ+1< A.card:=by omega
 have hSconnect:κ+2< S.card:=by omega
 have hAmin:leftLower<=A.card:=by omega
 have hSmin:rightLower<=S.card:=by omega
 have hArea:leftLower*rightLower<=A.card*S.card:=
  Nat.mul_le_mul hAmin hSmin
 have hPalette:=db
  G A S u v huv
  (i9 G κ u v)
  (iT G κ u v)
  (fun t ht=> l1 G κ u v ht)
  κ hb hSconnect hAconnect
  (fun x hx=> lD G κ u v hx)
  (fun y hy=> li G κ u v hy)
  colors C hRainbow
 exact hArea.trans hPalette
theorem gb {a b κ r:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b))
  (hSparse:2*aj G< (r+1)*(κ+1)):
  (aB G κ).card<=r:=by
 by_contra h
 have hlarge:r+1<=(aB G κ).card:=by omega
 have hmul:=Nat.mul_le_mul_right (κ+1) hlarge
 have hcount:=dr G κ
 omega
theorem bC
  {a b α κ r leftLower rightLower colors:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b))
  (u v:Fin a) (huv:G.Adj (.inl u) (.inl v))
  (hCommon:α<=aJ G (.inl u) (.inl v))
  (hSparse:2*aj G< (r+1)*(κ+1))
  (hb:2*κ+2< b)
  (hLeftConnect:2*κ+r+3< a)
  (hRightConnect:κ+r+2< α)
  (hLeftSize:leftLower+r+2<=a)
  (hRightSize:rightLower+r<=α)
  (C:G.EdgeLabeling (Fin colors))
  (hRainbow:ab 7 G C):
  leftLower*rightLower<=colors+aj G:=by
 exact iE G u v huv hCommon
  (gb G hSparse) hb hLeftConnect
  hRightConnect hLeftSize hRightSize C hRainbow
end Erdos809.NearBipartite
namespace Erdos809
open Finset
variable {a b:ℕ}
def ba (G:SimpleGraph (Fin a ⊕ Fin b)):
  SimpleGraph (Fin b ⊕ Fin a):=
 G.comap (Equiv.sumComm (Fin b) (Fin a))
def dz (G:SimpleGraph (Fin a ⊕ Fin b)):
  ba G ↪g G:=
 SimpleGraph.Embedding.comap
  (Equiv.sumComm (Fin b) (Fin a)).toEmbedding G
theorem b8 (G:SimpleGraph (Fin a ⊕ Fin b))
  (y:Fin b) (x:Fin a):
  (ba G).Adj (.inl y) (.inr x)↔
   G.Adj (.inl x) (.inr y):=by
 change G.Adj (.inr y) (.inl x)↔_
 exact G.adj_comm _ _
theorem dt (G:SimpleGraph (Fin a ⊕ Fin b)):
  aj (ba G)=aj G:=by
 classical
 unfold aj
 refine Finset.card_bij (fun p _=> (p.2,p.1)) ?_ ?_ ?_
 ·intro p hp
  simp only [aL,Finset.mem_filter,Finset.mem_univ,true_and] at hp ⊢
  exact (b8 G p.1 p.2).not.mp hp
 ·intro p hp q hq he
  exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
 ·intro p hp
  refine ⟨(p.2,p.1),?_,by cases p;rfl⟩
  simp only [aL,Finset.mem_filter,Finset.mem_univ,true_and] at hp ⊢
  exact (b8 G p.2 p.1).not.mpr hp
theorem gU (G:SimpleGraph (Fin a ⊕ Fin b))
  {K:Type*} (C:G.EdgeLabeling K)
  (hRainbow:ab 7 G C):
  ab 7 (ba G)
   (C.pullback (dz G)):=by
 intro q hq hAdj
 let e:=Equiv.sumComm (Fin b) (Fin a)
 have hq':Function.Injective (fun i:Fin 7=> e (q i)):=
  e.injective.comp hq
 have hAdj':∀ i:Fin 7,G.Adj (e (q i)) (e (q (i+1))):=by
  intro i
  exact hAdj i
 have h:=hRainbow (fun i=> e (q i)) hq' hAdj'
 have hlabels (i:Fin 7):
   (C.pullback (dz G)).get (q i) (q (i+1)) (hAdj i)=
    C.get (e (q i)) (e (q (i+1))) (hAdj' i):=by
  rfl
 simpa only [hlabels] using h
end Erdos809
namespace Erdos809
open Finset
theorem gn {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (u v:Fin b):
  aJ (ba G) (.inl u) (.inl v)=
   aJ G (.inr u) (.inr v):=by
 classical
 unfold aJ
 apply congrArg Finset.card
 ext x
 simp only [Finset.mem_filter,Finset.mem_univ,true_and]
 change
  (G.Adj (.inr u) (.inl x)/\G.Adj (.inr v) (.inl x))↔
   (G.Adj (.inl x) (.inr u)/\G.Adj (.inl x) (.inr v))
 exact and_congr (G.adj_comm _ _) (G.adj_comm _ _)
namespace NearBipartite
theorem dN
  {a b α κ r markedLower commonLower colors:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b))
  (u v:Fin b) (huv:G.Adj (.inr u) (.inr v))
  (hCommon:α<=aJ G (.inr u) (.inr v))
  (hSparse:2*aj G< (r+1)*(κ+1))
  (ha:2*κ+2< a)
  (hMarkedConnect:2*κ+r+3< b)
  (hCommonConnect:κ+r+2< α)
  (hMarkedSize:markedLower+r+2<=b)
  (hCommonSize:commonLower+r<=α)
  (C:G.EdgeLabeling (Fin colors))
  (hRainbow:ab 7 G C):
  markedLower*commonLower<=colors+aj G:=by
 let H:=ba G
 let C':H.EdgeLabeling (Fin colors):=C.pullback (dz G)
 have huvH:H.Adj (.inl u) (.inl v):=huv
 have hCommonH:α<=aJ H (.inl u) (.inl v):=by
  rw [show H=ba G from rfl,gn]
  exact hCommon
 have hSparseH:2*aj H< (r+1)*(κ+1):=by
  rw [show H=ba G from rfl,dt]
  exact hSparse
 have hRainbowH:ab 7 H C':=
  gU G C hRainbow
 have h:=bC H u v huvH
  hCommonH hSparseH ha hMarkedConnect hCommonConnect hMarkedSize
  hCommonSize C' hRainbowH
 simpa [H,dt] using h
end NearBipartite
end Erdos809
namespace Erdos809
open Finset
theorem kE {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (x y:Fin a):
  (aI G).Adj (.inl x) (.inl y)↔G.Adj (.inl x) (.inl y):=by
 constructor
 ·intro h
  exact h.1
 ·intro h
  have hxy:x≠y:=by
   intro heq
   exact G.ne_of_adj h (congrArg Sum.inl heq)
  simpa [aI,hxy] using h
theorem kD {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (x y:Fin b):
  (aI G).Adj (.inr x) (.inr y)↔G.Adj (.inr x) (.inr y):=by
 constructor
 ·intro h
  exact h.1
 ·intro h
  have hxy:x≠y:=by
   intro heq
   exact G.ne_of_adj h (congrArg Sum.inr heq)
  simpa [aI,hxy] using h
theorem l6 {a b:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b)) (u v:Fin a ⊕ Fin b):
  (aI G).Adj u v↔
   (∃ x y:Fin a,u=.inl x/\v=.inl y/\G.Adj (.inl x) (.inl y))\/
   (∃ x y:Fin b,u=.inr x/\v=.inr y/\G.Adj (.inr x) (.inr y)):=by
 cases u with
 | inl x=>
   cases v with
   | inl y=> simp [kE]
   | inr y=> simp [aI]
 | inr x=>
   cases v with
   | inl y=> simp [aI]
   | inr y=> simp [kD]
end Erdos809
namespace Erdos809.NearBipartite
theorem dU
  {a b α κ high δ r β markedLower commonLower colors:ℕ}
  (G:SimpleGraph (Fin a ⊕ Fin b))
  (hSide:β<=a/\β<=b)
  (hTuran:(a+b)*(a+b)/4< Nat.card G.edgeSet)
  (hMaximumCut:cf G)
  (hSparse:2*aj G< (r+1)*(κ+1))
  (hLowOutside:α+2*κ<=β)
  (hCover:α+2*high<=β)
  (hLowGap:2*(α+κ)+δ<=β)
  (hHighAbove:κ< high)
  (hHighGap:r+δ<=high)
  (hSmall:r<=δ)
  (hCrossConnect:2*κ+2< β)
  (hMarkedConnect:2*κ+r+3< β)
  (hCommonConnect:κ+r+2< α)
  (hMarkedSize:markedLower+r+2<=β)
  (hCommonSize:commonLower+r<=α)
  (C:G.EdgeLabeling (Fin colors))
  (hRainbow:ab 7 G C):
  markedLower*commonLower<=colors+aj G:=by
 obtain ⟨u,v,huv,hCommon⟩:=
  dh G hSide
   hTuran hMaximumCut hSparse hLowOutside hCover hLowGap
   hHighAbove hHighGap hSmall
 rcases (l6 G u v).mp huv with hLeft | hRight
 ·obtain ⟨x,y,rfl,rfl,hxy⟩:=hLeft
  exact bC G x y hxy
   hCommon hSparse (lt_of_lt_of_le hCrossConnect hSide.2)
   (lt_of_lt_of_le hMarkedConnect hSide.1) hCommonConnect
   (hMarkedSize.trans hSide.1) hCommonSize C hRainbow
 ·obtain ⟨x,y,rfl,rfl,hxy⟩:=hRight
  exact dN G x y hxy
   hCommon hSparse (lt_of_lt_of_le hCrossConnect hSide.1)
   (lt_of_lt_of_le hMarkedConnect hSide.2) hCommonConnect
   (hMarkedSize.trans hSide.2) hCommonSize C hRainbow
end Erdos809.NearBipartite
namespace Erdos809.NearBipartite
end Erdos809.NearBipartite
namespace Erdos809.NearBipartite
def ai (m:ℕ->ℕ) (n:ℕ):ℕ:=
 2*(Nat.sqrt (m n)+1)
theorem bm (m:ℕ->ℕ) (n:ℕ):
  2*m n< (ai m n+1)^2:=by
 have hsqrt:=Nat.lt_succ_sqrt' (m n)
 dsimp [ai]
 nlinarith
end Erdos809.NearBipartite
namespace Erdos809.NearBipartite
def ar (a b:ℕ->ℕ) (n:ℕ):ℕ:=min (a n) (b n)
def b2 (a b m:ℕ->ℕ) (n:ℕ):ℕ:=
 ar a b n/2-2*ai m n
def bV (a b m:ℕ->ℕ) (n:ℕ):ℕ:=
 ar a b n-(ai m n+2)
def bW (a b m:ℕ->ℕ) (n:ℕ):ℕ:=
 b2 a b m n-ai m n
theorem cc (β q:ℕ)
  (hq:0< q) (hmargin:12*q+12<=β):
  (β/2-2*q)+2*q<=β/\
  (β/2-2*q)+2*(2*q)<=β/\
  2*((β/2-2*q)+q)+q<=β/\
  q< 2*q/\
  q+q<=2*q/\
  q<=q/\
  2*q+2< β/\
  2*q+q+3< β/\
  q+q+2< β/2-2*q/\
  (β-q-2)+q+2<=β/\
  ((β/2-2*q)-q)+q<=β/2-2*q:=by
 omega
end Erdos809.NearBipartite
namespace Erdos809.NearBipartite
end Erdos809.NearBipartite
namespace Erdos809.NearBipartite
end Erdos809.NearBipartite
namespace Erdos809.NearRegular
open Classical Finset
noncomputable section
def ce {n:ℕ} (A:Finset (Fin n)):
  Fin A.card ⊕ Fin Aᶜ.card ≃ Fin n:=
 (Equiv.sumCongr (A.equivFin.symm)
  ((Aᶜ).equivFin.symm.trans
   (Equiv.subtypeEquivRight (fun v:Fin n=> by simp)))).trans
  (Equiv.sumCompl (fun v:Fin n=> v∈A))
@[simp] theorem cutEquiv_inl_mem {n:ℕ} (A:Finset (Fin n))
  (i:Fin A.card):ce A (.inl i)∈A:=by
 change ((A.equivFin.symm i:A):Fin n)∈A
 exact (A.equivFin.symm i).property
@[simp] theorem cutEquiv_inr_not_mem {n:ℕ} (A:Finset (Fin n))
  (j:Fin Aᶜ.card):ce A (.inr j)∉A:=by
 change ((Aᶜ).equivFin.symm j:Fin n)∉A
 exact Finset.mem_compl.mp ((Aᶜ).equivFin.symm j).property
theorem jG {n:ℕ} (A:Finset (Fin n))
  {v:Fin n} (hv:v∈A):
  ∃ i:Fin A.card,ce A (.inl i)=v:=by
 refine ⟨A.equivFin ⟨v,hv⟩,?_⟩
 simp [ce]
theorem mE {n:ℕ} (A:Finset (Fin n))
  {v:Fin n} (hv:v∉A):
  ∃ j:Fin Aᶜ.card,ce A (.inr j)=v:=by
 have hvcomp:v∈Aᶜ:=by simpa using hv
 refine ⟨(Aᶜ).equivFin ⟨v,hvcomp⟩,?_⟩
 simp [ce]
def bP {n:ℕ} (G:SimpleGraph (Fin n))
  (A:Finset (Fin n)):
  SimpleGraph (Fin A.card ⊕ Fin Aᶜ.card):=
 G.comap (ce A)
@[simp] theorem relabeledGraph_adj_iff {n:ℕ} (G:SimpleGraph (Fin n))
  (A:Finset (Fin n)) (u v:Fin A.card ⊕ Fin Aᶜ.card):
  (bP G A).Adj u v↔G.Adj (ce A u) (ce A v):=
 Iff.rfl
theorem bU {n:ℕ} (G:SimpleGraph (Fin n))
  (A:Finset (Fin n)):
  (bP G A).edgeFinset.card=G.edgeFinset.card:=by
 classical
 exact (SimpleGraph.Iso.comap (ce A) G).card_edgeFinset_eq
theorem er {n:ℕ}
  (G:SimpleGraph (Fin n)) (A:Finset (Fin n)):
  (bO (bP G A)).card=
   (bZ G A).card:=by
 classical
 refine Finset.card_bij
  (fun p _=> (ce A (.inl p.1),ce A (.inr p.2))) ?_ ?_ ?_
 ·intro ⟨i,j⟩ hp
  have hAdj:G.Adj (ce A (.inl i)) (ce A (.inr j)):=by
   simpa [bO,bP] using hp
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_product.mpr ⟨cutEquiv_inl_mem A i,
   Finset.mem_compl.mpr (cutEquiv_inr_not_mem A j)⟩,hAdj⟩
 ·intro ⟨i,j⟩ _ ⟨i',j'⟩ _ h
  have hi:Sum.inl i=Sum.inl i':=
   (ce A).injective (congrArg Prod.fst h)
  have hj:Sum.inr j=Sum.inr j':=
   (ce A).injective (congrArg Prod.snd h)
  exact Prod.ext (Sum.inl_injective hi) (Sum.inr_injective hj)
 ·intro ⟨u,v⟩ hq
  obtain ⟨hprod,hAdj⟩:=Finset.mem_filter.mp hq
  obtain ⟨hu,hv⟩:=Finset.mem_product.mp hprod
  obtain ⟨i,hi⟩:=jG A hu
  obtain ⟨j,hj⟩:=mE A (Finset.mem_compl.mp hv)
  refine ⟨(i,j),?_,Prod.ext hi hj⟩
  simp [bO,bP,hi,hj,hAdj]
theorem cC {n:ℕ}
  (G:SimpleGraph (Fin n)) (A:Finset (Fin n)):
  ap (bP G A)=(a7 G A).card:=by
 classical
 let H:=bP G A
 have hEdges:Nat.card H.edgeSet=G.edgeFinset.card:=by
  calc
   Nat.card H.edgeSet=H.edgeFinset.card:=by
    rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
   _=G.edgeFinset.card:=bU G A
 have hPairs:
   (bO H).card+aj H=A.card*Aᶜ.card:=by
  have h:=Finset.card_filter_add_card_filter_not
   (s:=(univ:Finset (Fin A.card × Fin Aᶜ.card)))
   (p:=fun p:Fin A.card × Fin Aᶜ.card=>
    H.Adj (.inl p.1) (.inr p.2))
  simpa only [bO,aj,aL,
   Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using h
 have hIdentity:=cV H
 have hSplit:=b4 G A
 have hCross:=er G A
 dsimp [H] at hEdges hPairs hIdentity hCross
 omega
theorem eA {n:ℕ}
  (G:SimpleGraph (Fin n)) (S:Finset (Fin n)):
  a0 G S=(bZ G S).card:=by
 classical
 change (∑ u∈S,∑ v∈univ \ S,
  if G.Adj u v then (1:ℕ) else 0)=(bZ G S).card
 calc
  (∑ u∈S,∑ v∈univ \ S,
   if G.Adj u v then (1:ℕ) else 0)=
    ∑ p∈S.product (univ \ S),
     if G.Adj p.1 p.2 then (1:ℕ) else 0:=by
      exact (Finset.sum_product S (univ \ S)
       (fun p:Fin n × Fin n=> if G.Adj p.1 p.2 then (1:ℕ) else 0)).symm
  _=(bZ G S).card:=by
   simp [bZ,Finset.compl_eq_univ_sdiff]
theorem eX
  {V W:Type*} [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]
  (G:SimpleGraph W) (e:V ≃ W) (S:Finset V):
  a0 (G.comap e) S=
   a0 G (S.map e.toEmbedding):=by
 classical
 have hcomp:
   (univ \ S).map e.toEmbedding=
    (univ:Finset W) \ S.map e.toEmbedding:=by
  rw [Finset.map_sdiff,Finset.map_univ_equiv]
 change (∑ u∈S,∑ v∈univ \ S,
   if G.Adj (e u) (e v) then (1:ℕ) else 0)=
  ∑ x∈S.map e.toEmbedding,∑ y∈univ \ S.map e.toEmbedding,
   if G.Adj x y then (1:ℕ) else 0
 rw [←hcomp]
 simp only [Finset.sum_map,Equiv.coe_toEmbedding]
theorem lt {n:ℕ}
  (A:Finset (Fin n)):
  (b1 A.card Aᶜ.card).map (ce A).toEmbedding=A:=by
 classical
 ext v
 constructor
 ·intro hv
  obtain ⟨w,hw,rfl⟩:=Finset.mem_map.mp hv
  rcases w with i | j
  ·exact cutEquiv_inl_mem A i
  ·simp [b1] at hw
 ·intro hv
  obtain ⟨i,hi⟩:=jG A hv
  exact Finset.mem_map.mpr ⟨.inl i,by simp [b1],hi⟩
theorem b6 {n:ℕ}
  (G:SimpleGraph (Fin n)) (A:Finset (Fin n))
  (hmax:∀ B:Finset (Fin n),
   (bZ G B).card<=(bZ G A).card):
  cf (bP G A):=by
 intro S
 rw [show bP G A=G.comap (ce A) from rfl]
 rw [eX G (ce A) S,
  eX G (ce A) (b1 A.card Aᶜ.card)]
 rw [lt A]
 rw [eA,eA]
 exact hmax _
theorem fN {n:ℕ} (A:Finset (Fin n)):
  A.card+Aᶜ.card=n:=by
 simpa only [Fintype.card_fin] using A.card_add_card_compl
end
end Erdos809.NearRegular
namespace Erdos809
open Classical
namespace NearBipartite
theorem cG
  {a b i e:ℕ}
  (hTuran:(a+b)*(a+b)/4< e)
  (hEdge:e<=a*b+i):
  ((min a b:ℝ)-((a+b:ℕ):ℝ)/2)^2<=(i:ℝ):=by
 have hsq:(a+b)*(a+b)< 4*(a*b+i):=by
  have h:=(Nat.div_lt_iff_lt_mul (by norm_num:0< 4)).mp
   (lt_of_lt_of_le hTuran hEdge)
  omega
 have hsqR:(((a+b:ℕ):ℝ))^2<
   4*((a:ℝ)*(b:ℝ)+(i:ℝ)):=by
  have hcast:(((a+b:ℕ):ℝ))*(((a+b:ℕ):ℝ))<
    4*((a:ℝ)*(b:ℝ)+(i:ℝ)):=by
   exact_mod_cast hsq
  simpa only [pow_two] using hcast
 rcases le_total a b with hab | hba
 ·have habR:(a:ℝ)<=b:=by exact_mod_cast hab
  rw [min_eq_left habR]
  push_cast at hsqR ⊢
  nlinarith
 ·have hbaR:(b:ℝ)<=a:=by exact_mod_cast hba
  rw [min_eq_right hbaR]
  push_cast at hsqR ⊢
  nlinarith
end NearBipartite
end Erdos809
namespace Erdos809.NearRegular
noncomputable section
open Classical
end
end Erdos809.NearRegular
namespace Erdos809.NearRegular
noncomputable section
open Classical
theorem dd {m:ℕ}
  (G:SimpleGraph (Fin m)) (x y z:Fin m) (S:Finset (Fin m))
  (hpath:¬ aw G x y S)
  (hzA:z∈aa G x y S)
  (hzB:z∈aa G y x S)
  (δ r q:ℕ) (hmin:∀ v:Fin m,δ<=G.degree v)
  (hhalf:m<=2*δ+r)
  (hedgeUpper:4*G.edgeFinset.card<=m*m+q)
  (hTuran:m*m/4< Nat.card G.edgeSet):
  let T:=nC G
  let H:=bP G T
  4*ap H<=q+8*m*(r+S.card+1)/\
   aj H< ap H/\
   ((min T.card Tᶜ.card:ℝ)-(m:ℝ)/2)^2<=
    (ap H:ℝ):=by
 dsimp
 let T:=nC G
 let H:=bP G T
 have hOriginal:=bY G x y z S
  hpath hzA hzB δ r q hmin hhalf hedgeUpper
 have hMax:(a7 G T).card<=
   (a7 G (aa G x y S)).card:=
  i1 G (aa G x y S)
 have hInternalEq:ap H=(a7 G T).card:=by
  exact cC G T
 have hInternal:4*ap H<=q+8*m*(r+S.card+1):=by
  rw [hInternalEq]
  omega
 have hCard:Nat.card H.edgeSet=Nat.card G.edgeSet:=by
  calc
   Nat.card H.edgeSet=H.edgeFinset.card:=by
    rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
   _=G.edgeFinset.card:=bU G T
   _=Nat.card G.edgeSet:=by
    rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
 have hOrder:T.card+Tᶜ.card=m:=fN T
 have hTuranH:
   (T.card+Tᶜ.card)*(T.card+Tᶜ.card)/4< Nat.card H.edgeSet:=by
  rw [hOrder,hCard]
  exact hTuran
 have hMissing:=a6
  H hTuranH
 have hecount:=cV H
 have he:Nat.card H.edgeSet<=
   T.card*Tᶜ.card+ap H:=by omega
 have hgap:=NearBipartite.cG hTuranH he
 have hgap':((min T.card Tᶜ.card:ℝ)-(m:ℝ)/2)^2<=
   (ap H:ℝ):=by
  simpa only [hOrder] using hgap
 exact ⟨hInternal,hMissing,hgap'⟩
end
end Erdos809.NearRegular
namespace Erdos809.NearBipartite
open Classical
end Erdos809.NearBipartite
namespace Erdos809.NearBipartite
theorem cQ
  (F:Filter ℕ) (hF:F<=Filter.atTop):
  Filter.Tendsto (fun n:ℕ=> ((n:ℝ))⁻¹) F (nhds 0):=
 (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mono_left hF
theorem fV
  (F:Filter ℕ) (hF:F<=Filter.atTop)
  (leftLower rightLower colors missing:ℕ->ℕ)
  (hArea:∀ᶠ n:ℕ in F,
   leftLower n*rightLower n<=colors n+missing n)
  (hLeft:Filter.Tendsto
   (fun n:ℕ=> (leftLower n:ℝ)/(n:ℝ)) F (nhds (1/2:ℝ)))
  (hRight:Filter.Tendsto
   (fun n:ℕ=> (rightLower n:ℝ)/(n:ℝ)) F (nhds (1/4:ℝ)))
  (hMissing:Filter.Tendsto
   (fun n:ℕ=> (missing n:ℝ)/(n:ℝ)^2) F (nhds 0)):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ n:ℕ in F,
    1/8-ε<=(colors n:ℝ)/(n:ℝ)^2:=by
 have hLimit:Filter.Tendsto
   (fun n:ℕ=>
    ((leftLower n:ℝ)/(n:ℝ))*
     ((rightLower n:ℝ)/(n:ℝ))-
     (missing n:ℝ)/(n:ℝ)^2)
   F (nhds (1/8:ℝ)):=by
  convert (hLeft.mul hRight).sub hMissing using 1;norm_num
 intro ε hε
 have hNear:∀ᶠ n:ℕ in F,
   1/8-ε<=
    ((leftLower n:ℝ)/(n:ℝ))*
     ((rightLower n:ℝ)/(n:ℝ))-
     (missing n:ℝ)/(n:ℝ)^2:=
  hLimit.eventually (eventually_ge_nhds (by linarith))
 filter_upwards [hArea,hNear,hF (Filter.eventually_ge_atTop 1)]
   with n hArea_n hNear_n hn
 have hn0:(n:ℝ)≠0:=by exact_mod_cast (by omega:n≠0)
 have hsq:0<=(n:ℝ)^2:=sq_nonneg _
 have hcast:(leftLower n:ℝ)*(rightLower n:ℝ)<=
   (colors n:ℝ)+(missing n:ℝ):=by
  exact_mod_cast hArea_n
 have hdiv:
   ((leftLower n:ℝ)*(rightLower n:ℝ))/(n:ℝ)^2<=
    ((colors n:ℝ)+(missing n:ℝ))/(n:ℝ)^2:=
  div_le_div_of_nonneg_right hcast hsq
 have hmul:
   ((leftLower n:ℝ)/(n:ℝ))*
     ((rightLower n:ℝ)/(n:ℝ))=
    ((leftLower n:ℝ)*(rightLower n:ℝ))/(n:ℝ)^2:=by
  field_simp
 have hsum:
   ((colors n:ℝ)+(missing n:ℝ))/(n:ℝ)^2=
    (colors n:ℝ)/(n:ℝ)^2+
     (missing n:ℝ)/(n:ℝ)^2:=by
  rw [add_div]
 rw [hmul] at hNear_n
 rw [hsum] at hdiv
 linarith
theorem fG
  (F:Filter ℕ) (a b:ℕ->ℕ)
  (G:(n:ℕ)->SimpleGraph (Fin (a n) ⊕ Fin (b n)))
  (hTuran:∀ᶠ n:ℕ in F,
   (a n+b n)*(a n+b n)/4< Nat.card (G n).edgeSet)
  (hInternal:Filter.Tendsto
   (fun n:ℕ=> (ap (G n):ℝ)/(n:ℝ)^2)
   F (nhds 0)):
  Filter.Tendsto
   (fun n:ℕ=> (aj (G n):ℝ)/(n:ℝ)^2)
   F (nhds 0):=by
 have hNonneg:∀ᶠ n:ℕ in F,
   0<=(aj (G n):ℝ)/(n:ℝ)^2:=by
  filter_upwards [] with n
  positivity
 have hLe:∀ᶠ n:ℕ in F,
   (aj (G n):ℝ)/(n:ℝ)^2<=
    (ap (G n):ℝ)/(n:ℝ)^2:=by
  filter_upwards [hTuran] with n hn
  have hcount:=a6
   (G n) hn
  apply div_le_div_of_nonneg_right
  ·exact_mod_cast hcount.le
  ·exact sq_nonneg _
 exact squeeze_zero' hNonneg hLe hInternal
theorem ef
  (F:Filter ℕ) (hF:F<=Filter.atTop) (missing:ℕ->ℕ)
  (hm:Filter.Tendsto
   (fun n:ℕ=> (missing n:ℝ)/(n:ℝ)^2) F (nhds 0)):
  Filter.Tendsto
   (fun n:ℕ=> (ai missing n:ℝ)/(n:ℝ))
   F (nhds 0):=by
 have hsqrt:Filter.Tendsto
   (fun n:ℕ=> Real.sqrt ((missing n:ℝ)/(n:ℝ)^2))
   F (nhds 0):=by
  simpa only [Function.comp_def,Real.sqrt_zero] using
   (Real.continuous_sqrt.tendsto 0).comp hm
 have hinv:=cQ F hF
 have hupper:Filter.Tendsto
   (fun n:ℕ=> 2*Real.sqrt ((missing n:ℝ)/(n:ℝ)^2)+
    2*(n:ℝ)⁻¹)
   F (nhds 0):=by
  simpa using (hsqrt.const_mul 2).add (hinv.const_mul 2)
 apply squeeze_zero' ?_ ?_ hupper
 ·filter_upwards [hF (Filter.eventually_ge_atTop 1)] with n hn
  positivity
 ·filter_upwards [hF (Filter.eventually_ge_atTop 1)] with n hn
  have hnpos:(0:ℝ)< n:=by exact_mod_cast hn
  have hsq:(Nat.sqrt (missing n):ℝ)^2<=(missing n:ℝ):=by
   exact_mod_cast Nat.sqrt_le' (missing n)
  have hratio:
    (Nat.sqrt (missing n):ℝ)/(n:ℝ)<=
     Real.sqrt ((missing n:ℝ)/(n:ℝ)^2):=by
   apply Real.le_sqrt_of_sq_le
   rw [div_pow]
   exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
  calc
   (ai missing n:ℝ)/(n:ℝ)=
     2*((Nat.sqrt (missing n):ℝ)/(n:ℝ))+
      2*(n:ℝ)⁻¹:=by
    simp only [ai,Nat.cast_mul,Nat.cast_add,
     Nat.cast_ofNat]
    field_simp
    ring
   _<=2*Real.sqrt ((missing n:ℝ)/(n:ℝ)^2)+
     2*(n:ℝ)⁻¹:=by gcongr
end Erdos809.NearBipartite
namespace Erdos809.NearBipartite
theorem em
  (F:Filter ℕ) (hF:F<=Filter.atTop)
  (m a b:ℕ->ℕ)
  (G:(n:ℕ)->SimpleGraph (Fin (a n) ⊕ Fin (b n)))
  (hOrder:∀ᶠ n:ℕ in F,a n+b n=m n)
  (hm:Filter.Tendsto (fun n:ℕ=> (m n:ℝ)/(n:ℝ)) F (nhds 1))
  (hTuran:∀ᶠ n:ℕ in F,
   (a n+b n)*(a n+b n)/4< Nat.card (G n).edgeSet)
  (hInternal:Filter.Tendsto
   (fun n:ℕ=> (ap (G n):ℝ)/(n:ℝ)^2)
   F (nhds 0)):
  Filter.Tendsto
   (fun n:ℕ=> (ar a b n:ℝ)/(n:ℝ))
   F (nhds (1/2:ℝ)):=by
 have hsqzero:Filter.Tendsto
   (fun n:ℕ=>
    ((ar a b n:ℝ)/(n:ℝ)-
     ((m n:ℝ)/(n:ℝ))/2)^2)
   F (nhds 0):=by
  apply squeeze_zero' ?_ ?_ hInternal
  ·filter_upwards [] with n
   positivity
  ·filter_upwards [hOrder,hTuran,
    hF (Filter.eventually_ge_atTop 1)]
    with n horder hturan hn
   have hecount:=cV (G n)
   have he:Nat.card (G n).edgeSet<=
     a n*b n+ap (G n):=by omega
   have hgap:=cG hturan he
   have hnpos:(0:ℝ)< n:=by exact_mod_cast hn
   have hgap':((ar a b n:ℝ)-(m n:ℝ)/2)^2<=
     (ap (G n):ℝ):=by
    simpa [ar,horder] using hgap
   have hdiv:=div_le_div_of_nonneg_right hgap' (sq_nonneg (n:ℝ))
   have heq:
     ((ar a b n:ℝ)/(n:ℝ)-
       ((m n:ℝ)/(n:ℝ))/2)^2=
     ((ar a b n:ℝ)-(m n:ℝ)/2)^2/(n:ℝ)^2:=by
    field_simp
   rw [heq]
   exact hdiv
 have habs:Filter.Tendsto
   (fun n:ℕ=> |(ar a b n:ℝ)/(n:ℝ)-
    ((m n:ℝ)/(n:ℝ))/2|)
   F (nhds 0):=by
  simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq_eq_abs] using
   (Real.continuous_sqrt.tendsto 0).comp hsqzero
 have hdiff:Filter.Tendsto
   (fun n:ℕ=> (ar a b n:ℝ)/(n:ℝ)-
    ((m n:ℝ)/(n:ℝ))/2)
   F (nhds 0):=by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq,sub_zero] using habs
 have hsum:=hdiff.add (hm.div_const 2)
 convert hsum using 1
 ·ext n;ring
 ·norm_num
theorem d9
  (F:Filter ℕ) (hF:F<=Filter.atTop)
  (a b missing:ℕ->ℕ)
  (hβ:Filter.Tendsto
   (fun n:ℕ=> (ar a b n:ℝ)/(n:ℝ))
   F (nhds (1/2:ℝ)))
  (hq:Filter.Tendsto
   (fun n:ℕ=> (ai missing n:ℝ)/(n:ℝ))
   F (nhds 0)):
  ∀ᶠ n:ℕ in F,
   12*ai missing n+12<=ar a b n:=by
 have hinv:=cQ F hF
 have hgap:Filter.Tendsto
   (fun n:ℕ=> (ar a b n:ℝ)/(n:ℝ)-
    12*((ai missing n:ℝ)/(n:ℝ))-
    12*(n:ℝ)⁻¹)
   F (nhds (1/2:ℝ)):=by
  convert (hβ.sub (hq.const_mul 12)).sub (hinv.const_mul 12) using 1
  norm_num
 have hpositive:∀ᶠ n:ℕ in F,
   0< (ar a b n:ℝ)/(n:ℝ)-
    12*((ai missing n:ℝ)/(n:ℝ))-
    12*(n:ℝ)⁻¹:=
  hgap.eventually (eventually_gt_nhds (by norm_num:(0:ℝ)< 1/2))
 filter_upwards [hpositive,hF (Filter.eventually_ge_atTop 1)]
   with n hpos hn
 have hnpos:(0:ℝ)< n:=by exact_mod_cast hn
 have hrewrite:
   (ar a b n:ℝ)/(n:ℝ)-
    12*((ai missing n:ℝ)/(n:ℝ))-
    12*(n:ℝ)⁻¹=
   ((ar a b n:ℝ)-
    12*(ai missing n:ℝ)-12)/(n:ℝ):=by
  field_simp
 rw [hrewrite] at hpos
 have hreal:12*(ai missing n:ℝ)+12<
   (ar a b n:ℝ):=by
  have:=(div_pos_iff_of_pos_right hnpos).mp hpos
  linarith
 exact_mod_cast (by exact_mod_cast hreal.le:
  12*ai missing n+12<=ar a b n)
end Erdos809.NearBipartite
namespace Erdos809.NearBipartite
theorem du
  (F:Filter ℕ) (f g:ℕ->ℕ) (x y:ℝ)
  (hf:Filter.Tendsto (fun n:ℕ=> (f n:ℝ)/(n:ℝ)) F (nhds x))
  (hg:Filter.Tendsto (fun n:ℕ=> (g n:ℝ)/(n:ℝ)) F (nhds y))
  (hle:∀ᶠ n:ℕ in F,g n<=f n):
  Filter.Tendsto (fun n:ℕ=> ((f n-g n:ℕ):ℝ)/(n:ℝ))
   F (nhds (x-y)):=by
 have heq:(fun n:ℕ=> ((f n-g n:ℕ):ℝ)/(n:ℝ))=ᶠ[F]
   (fun n:ℕ=> (f n:ℝ)/(n:ℝ)-(g n:ℝ)/(n:ℝ)):=by
  filter_upwards [hle] with n h
  rw [Nat.cast_sub h,sub_div]
 exact (hf.sub hg).congr' heq.symm
theorem i7
  (F:Filter ℕ) (hF:F<=Filter.atTop)
  (f:ℕ->ℕ) (x:ℝ)
  (hf:Filter.Tendsto (fun n:ℕ=> (f n:ℝ)/(n:ℝ)) F (nhds x)):
  Filter.Tendsto (fun n:ℕ=> ((f n/2:ℕ):ℝ)/(n:ℝ))
   F (nhds (x/2)):=by
 have hinv:=cQ F hF
 have hrem:Filter.Tendsto
   (fun n:ℕ=> ((f n % 2:ℕ):ℝ)/(n:ℝ))
   F (nhds 0):=by
  apply squeeze_zero' ?_ ?_ hinv
  ·filter_upwards [hF (Filter.eventually_ge_atTop 1)] with n hn
   positivity
  ·filter_upwards [hF (Filter.eventually_ge_atTop 1)] with n hn
   have hmod:f n % 2<=1:=by omega
   have hcast:((f n % 2:ℕ):ℝ)<=1:=by exact_mod_cast hmod
   simpa [one_div] using
    (div_le_div_of_nonneg_right hcast (by positivity:(0:ℝ)<=n))
 have hcalc:Filter.Tendsto
   (fun n:ℕ=> ((f n:ℝ)/(n:ℝ)-
    ((f n % 2:ℕ):ℝ)/(n:ℝ))/2)
   F (nhds (x/2)):=by
  simpa using (hf.sub hrem).div_const 2
 have heq:(fun n:ℕ=> ((f n/2:ℕ):ℝ)/(n:ℝ))=
   (fun n:ℕ=> ((f n:ℝ)/(n:ℝ)-
    ((f n % 2:ℕ):ℝ)/(n:ℝ))/2):=by
  funext n
  have hmod:=Nat.mod_add_div (f n) 2
  have hcast:((f n % 2:ℕ):ℝ)+
    2*((f n/2:ℕ):ℝ)=(f n:ℝ):=by
   exact_mod_cast hmod
  by_cases hn:n=0
  ·simp [hn]
  ·have hnreal:(n:ℝ)≠0:=by exact_mod_cast hn
   field_simp
   linarith
 rw [heq]
 exact hcalc
theorem ir
  (F:Filter ℕ) (hF:F<=Filter.atTop)
  (a b missing:ℕ->ℕ)
  (hβ:Filter.Tendsto
   (fun n:ℕ=> (ar a b n:ℝ)/(n:ℝ))
   F (nhds (1/2:ℝ)))
  (hq:Filter.Tendsto
   (fun n:ℕ=> (ai missing n:ℝ)/(n:ℝ))
   F (nhds 0)):
  Filter.Tendsto
   (fun n:ℕ=> (bV a b missing n:ℝ)/(n:ℝ))
   F (nhds (1/2:ℝ))/\
  Filter.Tendsto
   (fun n:ℕ=> (bW a b missing n:ℝ)/(n:ℝ))
   F (nhds (1/4:ℝ)):=by
 have hmargin:=d9 F hF a b missing hβ hq
 have hinv:=cQ F hF
 have hqplus:Filter.Tendsto
   (fun n:ℕ=> ((ai missing n+2:ℕ):ℝ)/(n:ℝ))
   F (nhds 0):=by
  convert hq.add (hinv.const_mul 2) using 1
  ·ext n
   simp only [Nat.cast_add,Nat.cast_ofNat,div_eq_mul_inv]
   ring
  ·norm_num
 have htwoq:Filter.Tendsto
   (fun n:ℕ=> ((2*ai missing n:ℕ):ℝ)/(n:ℝ))
   F (nhds 0):=by
  convert hq.const_mul 2 using 1
  ·ext n
   simp [mul_div_assoc]
  ·norm_num
 have hhalf:=i7 F hF
  (ar a b) (1/2:ℝ) hβ
 have hhalf':Filter.Tendsto
   (fun n:ℕ=> ((ar a b n/2:ℕ):ℝ)/(n:ℝ))
   F (nhds (1/4:ℝ)):=by
  convert hhalf using 1
  norm_num
 have hα:Filter.Tendsto
   (fun n:ℕ=> (b2 a b missing n:ℝ)/(n:ℝ))
   F (nhds (1/4:ℝ)):=by
  have hle:∀ᶠ n:ℕ in F,
    2*ai missing n<=ar a b n/2:=by
   filter_upwards [hmargin] with n hn
   omega
  simpa only [b2,sub_zero] using du
   F (fun n=> ar a b n/2)
   (fun n=> 2*ai missing n)
   (1/4:ℝ) 0 hhalf' htwoq hle
 have hmarked:Filter.Tendsto
   (fun n:ℕ=> (bV a b missing n:ℝ)/(n:ℝ))
   F (nhds (1/2:ℝ)):=by
  have hle:∀ᶠ n:ℕ in F,
    ai missing n+2<=ar a b n:=by
   filter_upwards [hmargin] with n hn
   omega
  simpa only [bV,sub_zero] using du
   F (ar a b)
   (fun n=> ai missing n+2)
   (1/2:ℝ) 0 hβ hqplus hle
 have hcommon:Filter.Tendsto
   (fun n:ℕ=> (bW a b missing n:ℝ)/(n:ℝ))
   F (nhds (1/4:ℝ)):=by
  have hle:∀ᶠ n:ℕ in F,
    ai missing n<=b2 a b missing n:=by
   filter_upwards [hmargin] with n hn
   dsimp [b2]
   omega
  simpa only [bW,sub_zero] using du
   F (b2 a b missing) (ai missing)
   (1/4:ℝ) 0 hα hq hle
 exact ⟨hmarked,hcommon⟩
end Erdos809.NearBipartite
namespace Erdos809.NearBipartite
theorem bK
  (F:Filter ℕ) (hF:F<=Filter.atTop)
  (m a b colors:ℕ->ℕ)
  (G:(n:ℕ)->SimpleGraph (Fin (a n) ⊕ Fin (b n)))
  (C:(n:ℕ)->(G n).EdgeLabeling (Fin (colors n)))
  (hOrder:∀ n,a n+b n=m n)
  (hm:Filter.Tendsto (fun n:ℕ=> (m n:ℝ)/(n:ℝ)) F (nhds 1))
  (hTuran:∀ᶠ n:ℕ in F,
   m n*m n/4< Nat.card (G n).edgeSet)
  (hMaximumCut:∀ᶠ n:ℕ in F,cf (G n))
  (hInternal:Filter.Tendsto
   (fun n:ℕ=> (ap (G n):ℝ)/(n:ℝ)^2)
   F (nhds 0))
  (hRainbow:∀ᶠ n:ℕ in F,ab 7 (G n) (C n)):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ n:ℕ in F,
    1/8-ε<=(colors n:ℝ)/(n:ℝ)^2:=by
 let missing:ℕ->ℕ:=fun n=> aj (G n)
 let q:ℕ->ℕ:=ai missing
 let β:ℕ->ℕ:=ar a b
 let α:ℕ->ℕ:=b2 a b missing
 let marked:ℕ->ℕ:=bV a b missing
 let common:ℕ->ℕ:=bW a b missing
 have hTuranCut:∀ᶠ n:ℕ in F,
   (a n+b n)*(a n+b n)/4< Nat.card (G n).edgeSet:=by
  filter_upwards [hTuran] with n hn
  simpa only [hOrder n] using hn
 have hMissing:Filter.Tendsto
   (fun n:ℕ=> (missing n:ℝ)/(n:ℝ)^2)
   F (nhds 0):=
  fG F a b G hTuranCut hInternal
 have hQ:Filter.Tendsto
   (fun n:ℕ=> (q n:ℝ)/(n:ℝ))
   F (nhds 0):=
  ef F hF missing hMissing
 have hBeta:Filter.Tendsto
   (fun n:ℕ=> (β n:ℝ)/(n:ℝ))
   F (nhds (1/2:ℝ)):=
  em F hF m a b G
   (Filter.Eventually.of_forall hOrder) hm hTuranCut hInternal
 have hMargin:∀ᶠ n:ℕ in F,12*q n+12<=β n:=
  d9 F hF a b missing hBeta hQ
 have hRatios:=ir F hF a b missing hBeta hQ
 apply fV F hF marked common colors missing
  ?_ hRatios.1 hRatios.2 hMissing
 filter_upwards [hTuranCut,hMaximumCut,hMargin,hRainbow]
   with n hturan hmax hmargin hrainbow
 have hqpos:0< q n:=by simp [q,ai]
 obtain ⟨hLowOutside,hCover,hLowGap,hHighAbove,hHighGap,
   hSmall,hCrossConnect,hMarkedConnect,hCommonConnect,
   hMarkedSize,hCommonSize⟩:=
  cc (β n) (q n) hqpos hmargin
 have hSparse:2*aj (G n)< (q n+1)*(q n+1):=by
  simpa [missing,q,pow_two] using
   bm missing n
 exact dU (G n)
  ⟨by exact min_le_left _ _,by exact min_le_right _ _⟩
  hturan hmax hSparse hLowOutside hCover hLowGap
  hHighAbove hHighGap hSmall hCrossConnect hMarkedConnect
  hCommonConnect hMarkedSize hCommonSize (C n) hrainbow
end Erdos809.NearBipartite
namespace Erdos809.NearRegular
noncomputable section
open Classical
def cl {m:ℕ}
  (G:SimpleGraph (Fin m)):Prop:=
 ∃ x y z:Fin m,∃ S:Finset (Fin m),
  S.card<=10/\
  ¬ aw G x y S/\
  z∈aa G x y S/\
  z∈aa G y x S
end
end Erdos809.NearRegular
namespace Erdos809.NearRegular
noncomputable section
open Classical
theorem dZ
  (B:Filter ℕ) (hB:B<=Filter.atTop)
  (m colors:ℕ->ℕ)
  (G:(n:ℕ)->SimpleGraph (Fin (m n)))
  (C:(n:ℕ)->(G n).EdgeLabeling (Fin (colors n)))
  (δ r q:ℕ->ℕ)
  (hm:Filter.Tendsto (fun n:ℕ=> (m n:ℝ)/(n:ℝ))
   B (nhds 1))
  (hMin:∀ᶠ n:ℕ in B,
   ∀ v:Fin (m n),δ n<=(G n).degree v)
  (hHalf:∀ᶠ n:ℕ in B,m n<=2*δ n+r n)
  (hEdgeUpper:∀ᶠ n:ℕ in B,
   4*(G n).edgeFinset.card<=m n*m n+q n)
  (hq:Filter.Tendsto
   (fun n:ℕ=> (q n:ℝ)/(n:ℝ)^2)
   B (nhds 0))
  (hr:Filter.Tendsto
   (fun n:ℕ=> (r n:ℝ)/(n:ℝ))
   B (nhds 0))
  (hTuran:∀ᶠ n:ℕ in B,
   m n*m n/4< Nat.card (G n).edgeSet)
  (hRainbow:∀ᶠ n:ℕ in B,
   ab 7 (G n) (C n)):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ n:ℕ in B,
    cl (G n)->
     1/8-ε<=(colors n:ℝ)/(n:ℝ)^2:=by
 let P:ℕ->Prop:=fun n=> cl (G n)
 let F:Filter ℕ:=B ⊓ Filter.principal {n | P n}
 have hFB:F<=B:=inf_le_left
 have hF:F<=Filter.atTop:=le_trans hFB hB
 have hP:∀ᶠ n:ℕ in F,P n:=by
  apply Filter.eventually_inf_principal.mpr
  exact Filter.Eventually.of_forall (fun n hn=> hn)
 let T:(n:ℕ)->Finset (Fin (m n)):=fun n=> nC (G n)
 let a:ℕ->ℕ:=fun n=> (T n).card
 let b:ℕ->ℕ:=fun n=> (T n)ᶜ.card
 let H:(n:ℕ)->SimpleGraph (Fin (a n) ⊕ Fin (b n)):=
  fun n=> bP (G n) (T n)
 let D:(n:ℕ)->(H n).EdgeLabeling (Fin (colors n)):=
  fun n=> (C n).pullback
   (SimpleGraph.Hom.comap (ce (T n)) (G n))
 let E:ℕ->ℕ:=fun n=> q n+8*m n*(r n+11)
 have hInv:Filter.Tendsto (fun n:ℕ=> ((n:ℝ))⁻¹)
   B (nhds 0):=
  (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mono_left hB
 have hE:Filter.Tendsto
   (fun n:ℕ=> (E n:ℝ)/(n:ℝ)^2)
   B (nhds 0):=by
  have hCalc:Filter.Tendsto
    (fun n:ℕ=>
     (q n:ℝ)/(n:ℝ)^2+
      8*((m n:ℝ)/(n:ℝ))*
       ((r n:ℝ)/(n:ℝ)+11*(n:ℝ)⁻¹))
    B (nhds 0):=by
   simpa only [mul_assoc,add_zero,mul_zero] using
    hq.add ((hm.mul (hr.add (hInv.const_mul 11))).const_mul 8)
  apply hCalc.congr'
  filter_upwards [hB (Filter.eventually_ge_atTop 1)] with n hn
  have hn0:(n:ℝ)≠0:=by exact_mod_cast (by omega:n≠0)
  dsimp [E]
  push_cast
  field_simp
 have hInternal:Filter.Tendsto
   (fun n:ℕ=> (ap (H n):ℝ)/(n:ℝ)^2)
   F (nhds 0):=by
  apply squeeze_zero' ?_ ?_ (hE.mono_left hFB)
  ·filter_upwards [] with n
   positivity
  ·filter_upwards [hP,hMin.filter_mono hFB,
    hHalf.filter_mono hFB,hEdgeUpper.filter_mono hFB,
    hTuran.filter_mono hFB]
    with n hnP hmin hhalf hedge hturan
   obtain ⟨x,y,z,S,hS,hpath,hzA,hzB⟩:=hnP
   have hcert:=dd
    (G n) x y z S hpath hzA hzB (δ n) (r n) (q n)
    hmin hhalf hedge hturan
   have hInternalCert:=hcert.1
   have hSBound:r n+S.card+1<=r n+11:=by omega
   have hProd:8*m n*(r n+S.card+1)<=
     8*m n*(r n+11):=Nat.mul_le_mul_left _ hSBound
   have hcount:ap (H n)<=E n:=by
    dsimp [H,T] at hInternalCert ⊢
    dsimp [E]
    omega
   have hcast:(ap (H n):ℝ)<=(E n:ℝ):=by
    exact_mod_cast hcount
   exact div_le_div_of_nonneg_right hcast (sq_nonneg _)
 have hOrder:∀ n,a n+b n=m n:=by
  intro n
  exact fN (T n)
 have hTuranH:∀ᶠ n:ℕ in F,
   m n*m n/4< Nat.card (H n).edgeSet:=by
  filter_upwards [hTuran.filter_mono hFB] with n hn
  have he:Nat.card (H n).edgeSet=Nat.card (G n).edgeSet:=by
   calc
    Nat.card (H n).edgeSet=(H n).edgeFinset.card:=by
     rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    _=(G n).edgeFinset.card:=bU (G n) (T n)
    _=Nat.card (G n).edgeSet:=by
     rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
  rw [he]
  exact hn
 have hMaximumCut:∀ᶠ n:ℕ in F,
   cf (H n):=by
  filter_upwards [] with n
  exact b6 (G n) (T n)
   (lW (G n))
 have hRainbowH:∀ᶠ n:ℕ in F,
   ab 7 (H n) (D n):=by
  filter_upwards [hRainbow.filter_mono hFB] with n hrainbow
  exact ds 7 (ce (T n)).toEmbedding (G n) (C n)
   hrainbow
 intro ε hε
 have hBound:=NearBipartite.bK
  F hF m a b colors H D hOrder (hm.mono_left hFB)
  hTuranH hMaximumCut hInternal hRainbowH ε hε
 exact Filter.eventually_inf_principal.mp hBound
theorem dY
  (φ m colors:ℕ->ℕ)
  (G:(j:ℕ)->SimpleGraph (Fin (m j)))
  (C:(j:ℕ)->(G j).EdgeLabeling (Fin (colors j)))
  (δ r q:ℕ->ℕ)
  (hφ:StrictMono φ)
  (hm:Filter.Tendsto (fun j:ℕ=> (m j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds 1))
  (hMin:∀ᶠ j:ℕ in Filter.atTop,
   ∀ v:Fin (m j),δ j<=(G j).degree v)
  (hHalf:∀ᶠ j:ℕ in Filter.atTop,m j<=2*δ j+r j)
  (hEdgeUpper:∀ᶠ j:ℕ in Filter.atTop,
   4*(G j).edgeFinset.card<=m j*m j+q j)
  (hq:Filter.Tendsto
   (fun j:ℕ=> (q j:ℝ)/(φ j:ℝ)^2)
   Filter.atTop (nhds 0))
  (hr:Filter.Tendsto
   (fun j:ℕ=> (r j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds 0))
  (hTuran:∀ᶠ j:ℕ in Filter.atTop,
   m j*m j/4< Nat.card (G j).edgeSet)
  (hRainbow:∀ᶠ j:ℕ in Filter.atTop,
   ab 7 (G j) (C j)):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ j:ℕ in Filter.atTop,
    cl (G j)->
     1/8-ε<=(colors j:ℝ)/(φ j:ℝ)^2:=by
 let ψ:ℕ->ℕ:=Function.invFun φ
 have hψ:∀ j,ψ (φ j)=j:=Function.leftInverse_invFun hφ.injective
 let B:Filter ℕ:=Filter.map φ Filter.atTop
 have hB:B<=Filter.atTop:=hφ.tendsto_atTop
 let m':ℕ->ℕ:=fun N=> m (ψ N)
 let colors':ℕ->ℕ:=fun N=> colors (ψ N)
 let δ':ℕ->ℕ:=fun N=> δ (ψ N)
 let r':ℕ->ℕ:=fun N=> r (ψ N)
 let q':ℕ->ℕ:=fun N=> q (ψ N)
 let G':(N:ℕ)->SimpleGraph (Fin (m' N)):=fun N=> G (ψ N)
 let C':(N:ℕ)->(G' N).EdgeLabeling (Fin (colors' N)):=
  fun N=> C (ψ N)
 have hmB:Filter.Tendsto
   (fun N:ℕ=> (m' N:ℝ)/(N:ℝ)) B (nhds 1):=by
  rw [Filter.tendsto_map'_iff]
  simpa only [Function.comp_def,m',hψ] using hm
 have hMinB:∀ᶠ N:ℕ in B,
   ∀ v:Fin (m' N),δ' N<=(G' N).degree v:=by
  rw [Filter.eventually_map]
  filter_upwards [hMin] with j hj
  change ∀ v:Fin (m (ψ (φ j))),
   δ (ψ (φ j))<=(G (ψ (φ j))).degree v
  rw [hψ j]
  exact hj
 have hHalfB:∀ᶠ N:ℕ in B,m' N<=2*δ' N+r' N:=by
  rw [Filter.eventually_map]
  filter_upwards [hHalf] with j hj
  simpa only [m',δ',r',hψ] using hj
 have hEdgeUpperB:∀ᶠ N:ℕ in B,
   4*(G' N).edgeFinset.card<=m' N*m' N+q' N:=by
  rw [Filter.eventually_map]
  filter_upwards [hEdgeUpper] with j hj
  change 4*(G (ψ (φ j))).edgeFinset.card<=
   m (ψ (φ j))*m (ψ (φ j))+q (ψ (φ j))
  rw [hψ j]
  exact hj
 have hqB:Filter.Tendsto
   (fun N:ℕ=> (q' N:ℝ)/(N:ℝ)^2) B (nhds 0):=by
  rw [Filter.tendsto_map'_iff]
  simpa only [Function.comp_def,q',hψ] using hq
 have hrB:Filter.Tendsto
   (fun N:ℕ=> (r' N:ℝ)/(N:ℝ)) B (nhds 0):=by
  rw [Filter.tendsto_map'_iff]
  simpa only [Function.comp_def,r',hψ] using hr
 have hTuranB:∀ᶠ N:ℕ in B,
   m' N*m' N/4< Nat.card (G' N).edgeSet:=by
  rw [Filter.eventually_map]
  filter_upwards [hTuran] with j hj
  change m (ψ (φ j))*m (ψ (φ j))/4<
   Nat.card (G (ψ (φ j))).edgeSet
  rw [hψ j]
  exact hj
 have hRainbowB:∀ᶠ N:ℕ in B,
   ab 7 (G' N) (C' N):=by
  rw [Filter.eventually_map]
  filter_upwards [hRainbow] with j hj
  change ab 7 (G (ψ (φ j))) (C (ψ (φ j)))
  rw [hψ j]
  exact hj
 intro ε hε
 have hBound:=dZ
  B hB m' colors' G' C' δ' r' q' hmB hMinB hHalfB
  hEdgeUpperB hqB hrB hTuranB hRainbowB ε hε
 rw [Filter.eventually_map] at hBound
 filter_upwards [hBound] with j hj
 have hj':cl (G (ψ (φ j)))->
   1/8-ε<=(colors (ψ (φ j)):ℝ)/(φ j:ℝ)^2:=hj
 rw [hψ j] at hj'
 exact hj'
end
end Erdos809.NearRegular
namespace Erdos809.NearRegular
open Classical
theorem c9
  (φ m colors δ r:ℕ->ℕ)
  (G:(j:ℕ)->SimpleGraph (Fin (m j)))
  (C:(j:ℕ)->(G j).EdgeLabeling (Fin (colors j)))
  (hφ:StrictMono φ)
  (hOrder:∀ᶠ j:ℕ in Filter.atTop,m j<=φ j)
  (hm:Filter.Tendsto
   (fun j:ℕ=> (m j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds 1))
  (hδ:Filter.Tendsto
   (fun j:ℕ=> (δ j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds (1/2:ℝ)))
  (hr:Filter.Tendsto
   (fun j:ℕ=> (r j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds 0))
  (hMin:∀ᶠ j:ℕ in Filter.atTop,
   ∀ v:Fin (m j),δ j<=(G j).degree v)
  (hHalf:∀ᶠ j:ℕ in Filter.atTop,m j<=2*δ j+r j)
  (hDense:∀ᶠ j:ℕ in Filter.atTop,
   m j*m j< 4*(G j).edgeFinset.card)
  (hRainbow:∀ᶠ j:ℕ in Filter.atTop,
   ab 7 (G j) (C j))
  (hOverlap:∀ ε:ℝ,0< ε->
   ∀ᶠ j:ℕ in Filter.atTop,
    (∃ (x y z:Fin (m j)) (S:Finset (Fin (m j))),
     S.card<=10/\¬ aw (G j) x y S/\
      z∈aa (G j) x y S/\
      z∈aa (G j) y x S)->
     (1/8:ℝ)-ε<=(colors j:ℝ)/(φ j:ℝ)^2):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ j:ℕ in Filter.atTop,
    (1/8:ℝ)-ε<=(colors j:ℝ)/(φ j:ℝ)^2:=by
 have hRainbowRobust:∀ᶠ j:ℕ in Filter.atTop,
   ab 7 (G j) (C j):=hRainbow
 exact fE φ m colors G
  (f7 φ m colors δ G C hφ
   hm hδ hRainbowRobust hDense hMin)
  (fq φ m colors hφ G C δ r
   hOrder hMin hHalf hδ hr hRainbow)
  hOverlap
theorem palette_lower_sparse_of_near_regular_hosts
  (φ m colors δ r q:ℕ->ℕ)
  (G:(j:ℕ)->SimpleGraph (Fin (m j)))
  (C:(j:ℕ)->(G j).EdgeLabeling (Fin (colors j)))
  (hφ:StrictMono φ)
  (hOrder:∀ᶠ j:ℕ in Filter.atTop,m j<=φ j)
  (hm:Filter.Tendsto
   (fun j:ℕ=> (m j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds 1))
  (hδ:Filter.Tendsto
   (fun j:ℕ=> (δ j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds (1/2:ℝ)))
  (hr:Filter.Tendsto
   (fun j:ℕ=> (r j:ℝ)/(φ j:ℝ))
   Filter.atTop (nhds 0))
  (hq:Filter.Tendsto
   (fun j:ℕ=> (q j:ℝ)/(φ j:ℝ)^2)
   Filter.atTop (nhds 0))
  (hMin:∀ᶠ j:ℕ in Filter.atTop,
   ∀ v:Fin (m j),δ j<=(G j).degree v)
  (hHalf:∀ᶠ j:ℕ in Filter.atTop,m j<=2*δ j+r j)
  (hDense:∀ᶠ j:ℕ in Filter.atTop,
   m j*m j< 4*(G j).edgeFinset.card)
  (hEdgeUpper:∀ᶠ j:ℕ in Filter.atTop,
   4*(G j).edgeFinset.card<=m j*m j+q j)
  (hRainbow:∀ᶠ j:ℕ in Filter.atTop,
   ab 7 (G j) (C j)):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ j:ℕ in Filter.atTop,
    (1/8:ℝ)-ε<=(colors j:ℝ)/(φ j:ℝ)^2:=by
 have hTuran:∀ᶠ j:ℕ in Filter.atTop,
   m j*m j/4< Nat.card (G j).edgeSet:=by
  filter_upwards [hDense] with j hj
  apply (Nat.div_lt_iff_lt_mul (by decide:0< 4)).2
  simpa only [SimpleGraph.card_edgeSet,Nat.card_eq_fintype_card,
   Nat.mul_comm] using hj
 have hOverlap:=dY
  φ m colors G C δ r q hφ hm hMin hHalf hEdgeUpper hq hr
   hTuran hRainbow
 exact c9
  φ m colors δ r G C hφ hOrder hm hδ hr hMin hHalf hDense
  hRainbow hOverlap
end Erdos809.NearRegular
namespace Erdos809
open Classical
theorem bL
  (φ colors:ℕ->ℕ)
  (G:(j:ℕ)->SimpleGraph (Fin (φ j)))
  (C:(j:ℕ)->(G j).EdgeLabeling (Fin (colors j)))
  (hφ:StrictMono φ)
  (hV:Filter.Tendsto
   (fun j=> NearRegularExtraction.graphDegreeVariance (G j))
   Filter.atTop (nhds 0))
  (hcard:∀ᶠ j:ℕ in Filter.atTop,
   Nat.card (G j).edgeSet=φ j*φ j/4+1)
  (hRainbow:∀ᶠ j:ℕ in Filter.atTop,
   ab 7 (G j) (C j)):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ j:ℕ in Filter.atTop,
    (1/8:ℝ)-ε<=(colors j:ℝ)/(φ j:ℝ)^2:=by
 have hcount:∀ᶠ j:ℕ in Filter.atTop,
   (G j).edgeFinset.card=φ j*φ j/4+1:=by
  filter_upwards [hcard] with j hj
  simpa only [Nat.card_eq_fintype_card,
   ←SimpleGraph.edgeFinset_card] using hj
 obtain ⟨m,δ,r,q,H,D,hm,hδ,hr,hq,hFinite⟩:=
  NearRegularExtraction.variance_extraction_colored_sparse_asymptotic
   φ hφ colors G C hV hcount hRainbow
 have hOrder:∀ᶠ j:ℕ in Filter.atTop,m j<=φ j:=by
  filter_upwards [hFinite] with j hj
  exact hj.1
 have hDense:∀ᶠ j:ℕ in Filter.atTop,
   m j*m j< 4*(H j).edgeFinset.card:=by
  filter_upwards [hFinite] with j hj
  exact hj.2.1
 have hUpper:∀ᶠ j:ℕ in Filter.atTop,
   4*(H j).edgeFinset.card<=m j*m j+q j:=by
  filter_upwards [hFinite] with j hj
  exact hj.2.2.1
 have hMin:∀ᶠ j:ℕ in Filter.atTop,
   ∀ v:Fin (m j),δ j<=(H j).degree v:=by
  filter_upwards [hFinite] with j hj
  exact hj.2.2.2.1
 have hHalf:∀ᶠ j:ℕ in Filter.atTop,
   m j<=2*δ j+r j:=by
  filter_upwards [hFinite] with j hj
  exact hj.2.2.2.2.1
 have hRainbowH:∀ᶠ j:ℕ in Filter.atTop,
   ab 7 (H j) (D j):=by
  filter_upwards [hFinite] with j hj
  exact hj.2.2.2.2.2
 exact NearRegular.palette_lower_sparse_of_near_regular_hosts
  φ m colors δ r q H D hφ hOrder hm hδ hr hq hMin hHalf
   hDense hUpper hRainbowH
end Erdos809
namespace Erdos809
theorem ff
  {n colors length e:ℕ} [NeZero length]
  (G:SimpleGraph (Fin n)) (C:G.EdgeLabeling (Fin colors))
  (hC:ab length G C)
  (he:e<=Nat.card G.edgeSet):
  ∃ (H:SimpleGraph (Fin n)),H<=G/\Nat.card H.edgeSet=e/\
   ∃ (D:H.EdgeLabeling (Fin colors)),
    ab length H D:=by
 classical
 have he':e<=G.edgeFinset.card:=by
  simpa [SimpleGraph.edgeFinset_card,Nat.card_eq_fintype_card] using he
 obtain ⟨s,hs,hcard⟩:=Finset.exists_subset_card_eq (s:=G.edgeFinset) he'
 let H:SimpleGraph (Fin n):=SimpleGraph.fromEdgeSet (s:Set (Sym2 (Fin n)))
 have hHedge:H.edgeSet=(s:Set (Sym2 (Fin n))):=by
  ext mf
  simp only [H,SimpleGraph.edgeSet_fromEdgeSet,Set.mem_sdiff]
  constructor
  ·exact And.left
  ·intro hedge
   exact ⟨hedge,by
    simpa only [Sym2.mem_diagSet] using
     G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hs hedge))⟩
 have hHG:H<=G:=by
  apply SimpleGraph.edgeSet_subset_edgeSet.mp
  rw [hHedge]
  intro mf hedge
  exact SimpleGraph.mem_edgeFinset.mp (hs hedge)
 have hHcard:Nat.card H.edgeSet=e:=by
  rw [Nat.card_coe_set_eq,hHedge,Set.ncard_coe_finset,hcard]
 let D:H.EdgeLabeling (Fin colors):=C.pullback (SimpleGraph.Hom.ofLE hHG)
 refine ⟨H,hHG,hHcard,D,?_⟩
 intro v hv hadj
 have hG:∀ i:Fin length,G.Adj (v i) (v (i+1)):=
  fun i=> hHG (hadj i)
 have hRainbow:=hC v hv hG
 have hcolor (i:Fin length):
   D.get (v i) (v (i+1)) (hadj i)=
    C.get (v i) (v (i+1)) (hG i):=by
  rfl
 simpa only [hcolor] using hRainbow
end Erdos809
namespace Erdos809
theorem eZ (n:ℕ):
  br n=bx n (n*n/4+1) 7:=by
 have hAdmissible (k:ℕ):
   d3 n k↔ix n (n*n/4+1) 7 k:=by
  constructor
  ·rintro ⟨G,C,hEdges,hRainbow⟩
   exact ⟨G,C,le_of_eq hEdges.symm,hRainbow⟩
  ·rintro ⟨G,C,hEdges,hRainbow⟩
   obtain ⟨H,_,hHedges,D,hHrainbow⟩:=
    ff G C hRainbow hEdges
   exact ⟨H,D,hHedges,hHrainbow⟩
 unfold br bx
 congr 1
 ext k
 exact hAdmissible k
end Erdos809
namespace Erdos809
noncomputable def dJ (n e:ℕ):ℝ:=
 (e:ℝ)/2+(n:ℝ)/2*Real.sqrt ((e:ℝ)-(n:ℝ)^2/4)
end Erdos809
namespace Erdos809
theorem gY (n:ℕ) (hn:4<=n):
  n*n/4+1<=n.choose 2:=by
 rw [Nat.choose_two_right]
 apply (Nat.le_div_iff_mul_le (by norm_num:0< 2)).2
 have hfloor:4*(n*n/4)<=n*n:=Nat.mul_div_le _ _
 have hnm:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by
  have h:n-1+1=n:=by omega
  have hcast:((n-1:ℕ):ℝ)+1=(n:ℝ):=by exact_mod_cast h
  linarith
 have hnreal:(4:ℝ)<=n:=by exact_mod_cast hn
 have hpoly:n*n+4<=2*(n*(n-1)):=by
  have hfactor:0<=((n:ℝ)-4)*((n:ℝ)+2):=
   mul_nonneg (by linarith) (by positivity)
  have hreal:((n*n+4:ℕ):ℝ)<=((2*(n*(n-1)):ℕ):ℝ):=by
   push_cast
   nlinarith
  exact_mod_cast hreal
 omega
theorem kU (n:ℕ) (hn:1<=n):
  0<=dJ n (n*n/4+1)/(n:ℝ)^2-1/8/\
   dJ n (n*n/4+1)/(n:ℝ)^2-1/8<=1/(n:ℝ):=by
 have hmod:=Nat.mod_add_div (n*n) 4
 have hmodlt:n*n % 4< 4:=Nat.mod_lt _ (by norm_num)
 have hdecomp:(n:ℝ)^2=
   4*((n*n/4:ℕ):ℝ)+((n*n % 4:ℕ):ℝ):=by
  have hcast:(((n*n % 4+4*(n*n/4):ℕ):ℝ))=
    ((n*n:ℕ):ℝ):=by exact_mod_cast hmod
  push_cast at hcast
  nlinarith
 have hmodreal:((n*n % 4:ℕ):ℝ)< 4:=by exact_mod_cast hmodlt
 have hedge_lo:(n:ℝ)^2/4<=((n*n/4+1:ℕ):ℝ):=by
  push_cast
  nlinarith
 have hedge_hi:((n*n/4+1:ℕ):ℝ)<=(n:ℝ)^2/4+1:=by
  push_cast
  have hmodnonneg:0<=((n*n % 4:ℕ):ℝ):=by positivity
  nlinarith
 let D:ℝ:=((n*n/4+1:ℕ):ℝ)-(n:ℝ)^2/4
 have hD0:0<=D:=by dsimp [D];linarith
 have hD1:D<=1:=by dsimp [D];linarith
 have hsqrt0:0<=Real.sqrt D:=Real.sqrt_nonneg _
 have hsqrt1:Real.sqrt D<=1:=(Real.sqrt_le_one).2 hD1
 have hnreal:(1:ℝ)<=n:=by exact_mod_cast hn
 have hnpos:(0:ℝ)< n:=by linarith
 have hn2:0< (n:ℝ)^2:=by positivity
 have hmain_lo:(n:ℝ)^2/8<=dJ n (n*n/4+1):=by
  dsimp [dJ]
  nlinarith [mul_nonneg (show 0<=(n:ℝ)/2 by positivity) hsqrt0]
 have hmain_hi:dJ n (n*n/4+1)<=(n:ℝ)^2/8+(n:ℝ):=by
  dsimp [dJ]
  nlinarith [mul_nonneg (show 0<=(n:ℝ)/2 by positivity)
   (sub_nonneg.mpr hsqrt1)]
 constructor
 ·have h:(1/8:ℝ)<=dJ n (n*n/4+1)/(n:ℝ)^2:=by
   apply (le_div_iff₀ hn2).2
   nlinarith
  linarith
 ·calc
   dJ n (n*n/4+1)/(n:ℝ)^2-1/8=
     (dJ n (n*n/4+1)-(n:ℝ)^2/8)/(n:ℝ)^2:=by
      field_simp
   _<=(n:ℝ)/(n:ℝ)^2:=
    (div_le_div_iff_of_pos_right hn2).2 (by linarith)
   _=1/(n:ℝ):=by field_simp
theorem j2:
  Filter.Tendsto
   (fun n:ℕ=> dJ n (n*n/4+1)/(n:ℝ)^2)
   Filter.atTop (nhds (1/8:ℝ)):=by
 refine Metric.tendsto_atTop.mpr ?_
 intro ε hε
 have hsmall:∀ᶠ n:ℕ in Filter.atTop,1/(n:ℝ)< ε:=
  tendsto_one_div_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hε)
 obtain ⟨N,hN⟩:=Filter.eventually_atTop.1 hsmall
 refine ⟨max 1 N,?_⟩
 intro n hn
 have hb:=kU n (by omega:1<=n)
 rw [Real.dist_eq,abs_of_nonneg hb.1]
 exact lt_of_le_of_lt hb.2 (hN n (by omega))
end Erdos809
namespace Erdos809.UpperBound
def cX (a b:ℕ):SimpleGraph (Fin a ⊕ Fin b):=
 (⊤:SimpleGraph (Fin a)) ⊕g (⊤:SimpleGraph (Fin b))
def b7 (a b:ℕ):SimpleGraph (Fin (a+b)):=
 (cX a b).map finSumFinEquiv
def cv (a b:ℕ):cX a b ≃g b7 a b:=
 SimpleGraph.Iso.map finSumFinEquiv (cX a b)
def bv (a b:ℕ):
  (cX a b).edgeSet ≃
   (⊤:SimpleGraph (Fin a)).edgeSet ⊕ (⊤:SimpleGraph (Fin b)).edgeSet:=
 SimpleGraph.edgeSetSumEquiv
theorem l9 (a:ℕ):
  Fintype.card (⊤:SimpleGraph (Fin a)).edgeSet=a.choose 2:=by
 classical
 rw [SimpleGraph.card_edgeSet,SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
  Fintype.card_fin]
noncomputable def bz (a:ℕ):
  (⊤:SimpleGraph (Fin a)).edgeSet ≃ Fin (a.choose 2):=
 Fintype.equivFinOfCardEq (l9 a)
theorem kR (a b:ℕ):
  Nat.card (cX a b).edgeSet=a.choose 2+b.choose 2:=by
 classical
 calc
  Nat.card (cX a b).edgeSet=
    Nat.card ((⊤:SimpleGraph (Fin a)).edgeSet ⊕
     (⊤:SimpleGraph (Fin b)).edgeSet):=by
   exact Nat.card_congr SimpleGraph.edgeSetSumEquiv
  _=Nat.card (⊤:SimpleGraph (Fin a)).edgeSet+
    Nat.card (⊤:SimpleGraph (Fin b)).edgeSet:=Nat.card_sum
  _=a.choose 2+b.choose 2:=by
   simp only [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
theorem gg (a b:ℕ):
  Nat.card (b7 a b).edgeSet=a.choose 2+b.choose 2:=by
 classical
 calc
  Nat.card (b7 a b).edgeSet=
    Nat.card (cX a b).edgeSet:=by
   exact Nat.card_congr (SimpleGraph.Iso.map finSumFinEquiv
    (cX a b)).mapEdgeSet.symm
  _=a.choose 2+b.choose 2:=kR a b
noncomputable def aZ (a b:ℕ):
  (cX a b).EdgeLabeling (Fin (max (a.choose 2) (b.choose 2))):=
 fun e=>
  match bv a b e with
  | .inl x=> Fin.castLE (Nat.le_max_left _ _) (bz a x)
  | .inr x=> Fin.castLE (Nat.le_max_right _ _) (bz b x)
theorem fX (a b:ℕ)
  (e:(⊤:SimpleGraph (Fin a)).edgeSet):
  aZ a b ((bv a b).symm (.inl e))=
   Fin.castLE (Nat.le_max_left _ _) (bz a e):=by
 simp [aZ]
theorem fB (a b:ℕ)
  (e:(⊤:SimpleGraph (Fin b)).edgeSet):
  aZ a b ((bv a b).symm (.inr e))=
   Fin.castLE (Nat.le_max_right _ _) (bz b e):=by
 simp [aZ]
theorem gm (a b:ℕ):
  Function.Injective (fun e:(⊤:SimpleGraph (Fin a)).edgeSet=>
   aZ a b ((bv a b).symm (.inl e))):=by
 intro e f h
 dsimp only at h
 rw [fX,fX] at h
 exact (bz a).injective (Fin.castLE_injective _ h)
theorem f3 (a b:ℕ):
  Function.Injective (fun e:(⊤:SimpleGraph (Fin b)).edgeSet=>
   aZ a b ((bv a b).symm (.inr e))):=by
 intro e f h
 dsimp only at h
 rw [fB,fB] at h
 exact (bz b).injective (Fin.castLE_injective _ h)
noncomputable def ca (a b:ℕ):
  (b7 a b).EdgeLabeling (Fin (max (a.choose 2) (b.choose 2))):=
 (aZ a b).pullback (cv a b).symm.toEmbedding
end Erdos809.UpperBound
namespace Erdos809.UpperBound
def nF {V W:Type*}:V ⊕ W->Bool
 | .inl _=> true
 | .inr _=> false
theorem nj {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
  {x y:V ⊕ W} (h:(G ⊕g H).Adj x y):nF x=nF y:=by
 cases x<;> cases y<;> simp_all [nF,SimpleGraph.sum]
theorem m7 {m:ℕ} (i:Fin m):
  (i.castSucc+1:Fin (m+1))=i.succ:=by
 ext
 simp
theorem lZ {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
  {m:ℕ} (v:Fin (m+1)->V ⊕ W)
  (h:∀ i:Fin (m+1),(G ⊕g H).Adj (v i) (v (i+1))):
  ∀ i,nF (v i)=nF (v 0):=by
 intro i
 induction i using Fin.induction with
 | zero=> rfl
 | succ i ih=>
   have hs:=nj (h i.castSucc)
   rw [m7] at hs
   exact hs.symm.trans ih
def fL {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
  (e:(G ⊕g H).edgeSet):Bool:=
 match SimpleGraph.edgeSetSumEquiv e with
 | .inl _=> true
 | .inr _=> false
theorem lY {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
  {x y:V ⊕ W} (h:(G ⊕g H).Adj x y):
  fL ⟨s(x,y),h⟩=nF x:=by
 cases x with
 | inl x=>
   cases y with
   | inl y=>
     change fL ((SimpleGraph.edgeSetSumEquiv).symm
      (.inl (⟨s(x,y),h⟩:G.edgeSet)))=true
     simp [fL]
   | inr y=> contradiction
 | inr x=>
   cases y with
   | inl y=> contradiction
   | inr y=>
     change fL ((SimpleGraph.edgeSetSumEquiv).symm
      (.inr (⟨s(x,y),h⟩:H.edgeSet)))=false
     simp [fL]
theorem iM {V W:Type*}
  {G:SimpleGraph V} {H:SimpleGraph W} {colors:ℕ}
  (C:(G ⊕g H).EdgeLabeling (Fin colors))
  (hleft:Function.Injective (fun e:G.edgeSet=>
   C (SimpleGraph.edgeSetSumEquiv.symm (.inl e))))
  (hright:Function.Injective (fun e:H.edgeSet=>
   C (SimpleGraph.edgeSetSumEquiv.symm (.inr e))))
  (e f:(G ⊕g H).edgeSet) (hs:fL e=fL f)
  (hc:C e=C f):e=f:=by
 let E:(G ⊕g H).edgeSet ≃ G.edgeSet ⊕ H.edgeSet:=SimpleGraph.edgeSetSumEquiv
 apply E.injective
 have hc':C (E.symm (E e))=C (E.symm (E f)):=by simpa using hc
 cases he:E e with
 | inl e'=>
   cases hf:E f with
   | inl f'=>
     have hef:e'=f':=hleft (by simpa [he,hf] using hc')
     simpa [he,hf] using hef
   | inr f'=>
     simp [fL,E,he,hf] at hs
 | inr e'=>
   cases hf:E f with
   | inl f'=>
     simp [fL,E,he,hf] at hs
   | inr f'=>
     have hef:e'=f':=hright (by simpa [he,hf] using hc')
     simpa [he,hf] using hef
theorem eK {V W:Type*}
  {G:SimpleGraph V} {H:SimpleGraph W} {colors m:ℕ}
  (C:(G ⊕g H).EdgeLabeling (Fin colors))
  (hleft:Function.Injective (fun e:G.edgeSet=>
   C (SimpleGraph.edgeSetSumEquiv.symm (.inl e))))
  (hright:Function.Injective (fun e:H.edgeSet=>
   C (SimpleGraph.edgeSetSumEquiv.symm (.inr e))))
  (hcycle:∀ (v:Fin (m+1)->V ⊕ W),Function.Injective v->
   Function.Injective (fun i:Fin (m+1)=> s(v i,v (i+1)))):
  ab (m+1) (G ⊕g H) C:=by
 intro v hv hadj i j hc
 apply hcycle v hv
 let ei:(G ⊕g H).edgeSet:=⟨s(v i,v (i+1)),hadj i⟩
 let ej:(G ⊕g H).edgeSet:=⟨s(v j,v (j+1)),hadj j⟩
 have hs:fL ei=fL ej:=by
  calc
   fL ei=nF (v i):=lY (hadj i)
   _=nF (v 0):=lZ v hadj i
   _=nF (v j):=(lZ v hadj j).symm
   _=fL ej:=(lY (hadj j)).symm
 have he:ei=ej:=iM C hleft hright ei ej hs hc
 exact congrArg Subtype.val he
theorem l7 {V W:Type*}
  {G:SimpleGraph V} {H:SimpleGraph W} {colors m:ℕ}
  (hm:2<=m) (C:(G ⊕g H).EdgeLabeling (Fin colors))
  (hleft:Function.Injective (fun e:G.edgeSet=>
   C (SimpleGraph.edgeSetSumEquiv.symm (.inl e))))
  (hright:Function.Injective (fun e:H.edgeSet=>
   C (SimpleGraph.edgeSetSumEquiv.symm (.inr e)))):
  ab (m+1) (G ⊕g H) C:=by
 apply eK C hleft hright
 intro v hv
 exact mr (by omega:3<=m+1) v hv
end Erdos809.UpperBound
namespace Erdos809.UpperBound
theorem ll (m a b:ℕ)
  (hSum:ab (m+1) (cX a b)
   (aZ a b)):
  ab (m+1) (b7 a b)
   (ca a b):=by
 exact f2 (m+1)
  (cv a b).symm.toEmbedding (aZ a b) hSum
theorem gB (m:ℕ) (hm:2<=m) (a b:ℕ):
  ab (m+1) (b7 a b)
   (ca a b):=by
 apply ll m a b
 exact l7 hm (aZ a b)
   (gm a b)
   (f3 a b)
end Erdos809.UpperBound
namespace Erdos809.UpperBound
theorem cL (k a b e:ℕ)
  (hk:3<=k) (he:e<=a.choose 2+b.choose 2):
  bx (a+b) e (2*k+1)<=
   max (a.choose 2) (b.choose 2):=by
 have hRainbow:ab (2*k+1)
   (b7 a b) (ca a b):=
  gB (2*k) (by omega) a b
 apply Nat.sInf_le
 exact ⟨b7 a b,ca a b,
  by simpa only [gg] using he,hRainbow⟩
end Erdos809.UpperBound
namespace Erdos809.UpperBound
theorem ln:
  Filter.Tendsto (fun n:ℕ=> ((Nat.sqrt n+2:ℕ):ℝ)/(n:ℝ))
   Filter.atTop (nhds 0):=by
 have hsqrt_nat:Filter.Tendsto Nat.sqrt Filter.atTop Filter.atTop:=by
  refine Filter.tendsto_atTop.2 ?_
  intro k
  filter_upwards [Filter.eventually_ge_atTop (k*k)] with n hn
  exact Nat.le_sqrt.mpr hn
 have hsqrt_real:Filter.Tendsto (fun n:ℕ=> (Nat.sqrt n:ℝ))
   Filter.atTop Filter.atTop:=
  tendsto_natCast_atTop_atTop.comp hsqrt_nat
 have hInvS:Filter.Tendsto (fun n:ℕ=> ((Nat.sqrt n:ℝ))⁻¹)
   Filter.atTop (nhds 0):=
  tendsto_inv_atTop_zero.comp hsqrt_real
 have hInvN:Filter.Tendsto (fun n:ℕ=> ((n:ℝ))⁻¹)
   Filter.atTop (nhds 0):=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
 have hupper:Filter.Tendsto
   (fun n:ℕ=> 1/(Nat.sqrt n:ℝ)+2/(n:ℝ))
   Filter.atTop (nhds 0):=by
  simpa [one_div,div_eq_mul_inv] using hInvS.add (hInvN.const_mul 2)
 apply squeeze_zero' ?_ ?_ hupper
 ·filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  positivity
 ·filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hspos_nat:0< Nat.sqrt n:=by
   have:1<=Nat.sqrt n:=Nat.le_sqrt.mpr (by omega)
   omega
  have hspos:(0:ℝ)< Nat.sqrt n:=by exact_mod_cast hspos_nat
  have hnpos:(0:ℝ)< n:=by exact_mod_cast hn
  have hsquare:(Nat.sqrt n:ℝ)^2<=n:=by
   exact_mod_cast Nat.sqrt_le' n
  have hratio:(Nat.sqrt n:ℝ)/n<=1/(Nat.sqrt n:ℝ):=by
   apply (div_le_div_iff₀ hnpos hspos).2
   nlinarith
  calc
   ((Nat.sqrt n+2:ℕ):ℝ)/(n:ℝ)=
     (Nat.sqrt n:ℝ)/n+2/n:=by push_cast;ring
   _<=1/(Nat.sqrt n:ℝ)+2/n:=add_le_add hratio le_rfl
theorem jL (ε:ℝ) (hε:0< ε):
  ∃ N:ℕ,∀ n:ℕ,N<=n->
   3*(n:ℝ)*((Nat.sqrt n:ℝ)+2)<=ε*(n:ℝ)^2:=by
 have ht:Filter.Tendsto
   (fun n:ℕ=> 3*(((Nat.sqrt n+2:ℕ):ℝ)/(n:ℝ)))
   Filter.atTop (nhds 0):=by
  simpa using ln.const_mul 3
 have hevent:∀ᶠ n:ℕ in Filter.atTop,
   3*(((Nat.sqrt n+2:ℕ):ℝ)/(n:ℝ))< ε:=
  ht.eventually (eventually_lt_nhds hε)
 obtain ⟨N,hN⟩:=Filter.eventually_atTop.1 hevent
 refine ⟨max 1 N,?_⟩
 intro n hn
 have hnpos:(0:ℝ)< n:=by
  exact_mod_cast (show 0< n by omega)
 have hsmall:3*(((Nat.sqrt n+2:ℕ):ℝ)/(n:ℝ))< ε:=
  hN n (by omega)
 have hsmall'':3*((Nat.sqrt n:ℝ)+2)/(n:ℝ)< ε:=by
  convert hsmall using 1
  push_cast
  ring
 have hsmall':3*((Nat.sqrt n:ℝ)+2)< ε*(n:ℝ):=
  (div_lt_iff₀ hnpos).mp hsmall''
 nlinarith
end Erdos809.UpperBound
namespace Erdos809.UpperBound
def nx (n e:ℕ):ℕ:=e-n*n/4
def largeSize (n e:ℕ):ℕ:=
 min n (n/2+Nat.sqrt (nx n e+n)+2)
def smallSize (n e:ℕ):ℕ:=n-largeSize n e
theorem sizes_add (n e:ℕ):largeSize n e+smallSize n e=n:=by
 exact Nat.add_sub_of_le (min_le_left _ _)
theorem gS (k:ℕ):
  (k.choose 2:ℝ)=(k:ℝ)*((k:ℝ)-1)/2:=by
 exact Nat.cast_choose_two ℝ k
theorem m3 (n:ℕ):
  ((n*n/4:ℕ):ℝ)<=(n:ℝ)^2/4/\
   (n:ℝ)^2/4< (n*n/4:ℕ)+1:=by
 have hmod:=Nat.mod_add_div (n*n) 4
 have hlt:=Nat.mod_lt (n*n) (by omega:0< 4)
 have hlo:4*(n*n/4)<=n*n:=by omega
 have hhi:n*n< 4*(n*n/4+1):=by omega
 have hloR:(4:ℝ)*(n*n/4:ℕ)<=(n:ℝ)*n:=by
  exact_mod_cast hlo
 have hhiR:(n:ℝ)*n< 4*(n*n/4+1:ℕ):=by
  exact_mod_cast hhi
 constructor<;> push_cast at*<;> nlinarith
theorem lG (n e:ℕ):smallSize n e<=largeSize n e:=by
 have hfloor:n<=2*(n/2)+1:=by
  have:=Nat.mod_add_div n 2
  have:=Nat.mod_lt n (by omega:0< 2)
  omega
 unfold smallSize largeSize
 omega
theorem edge_capacity (n e:ℕ) (hlo:n*n/4+1<=e)
  (hhi:e<=n.choose 2):
  e<=(largeSize n e).choose 2+(smallSize n e).choose 2:=by
 let q:=nx n e
 let s:=Nat.sqrt (q+n)
 let m:=n/2
 let a:=largeSize n e
 let b:=smallSize n e
 change e<=a.choose 2+b.choose 2
 have hqnat:n*n/4+q=e:=by
  dsimp [q,nx]
  omega
 by_cases hclip:n<=m+s+2
 ·have ha:a=n:=by simp [a,largeSize,q,s,m,min_eq_left hclip]
  have hb:b=0:=by simp [b,smallSize,ha,a]
  simpa [ha,hb] using hhi
 ·have haNat:a=m+s+2:=by
   simp [a,largeSize,q,s,m,min_eq_right (Nat.le_of_lt (lt_of_not_ge hclip))]
  have hab:(a:ℝ)+(b:ℝ)=n:=by
   exact_mod_cast sizes_add n e
  have ha:(a:ℝ)=m+s+2:=by exact_mod_cast haNat
  have hfloorNat:n<=2*m+1:=by
   have:=Nat.mod_add_div n 2
   have:=Nat.mod_lt n (by omega:0< 2)
   omega
  have hfloor:(n:ℝ)<=2*m+1:=by exact_mod_cast hfloorNat
  have hq:(q:ℝ)+n< ((s:ℝ)+1)^2:=by
   have:=Nat.lt_succ_sqrt' (q+n)
   dsimp [s] at*
   exact_mod_cast this
  have he:(e:ℝ)<=(n:ℝ)^2/4+q:=by
   have hf:=(m3 n).1
   have heq:((n*n/4:ℕ):ℝ)+q=e:=by
    exact_mod_cast hqnat
   linarith
  have hdiff:2*(s:ℝ)+3<=(a:ℝ)-b:=by linarith
  have hnon:0<=(a:ℝ)-b+(2*(s:ℝ)+3):=by
   have:(0:ℝ)<=s:=by positivity
   linarith
  have hsquare:(2*(s:ℝ)+3)^2<=((a:ℝ)-b)^2:=by
   nlinarith [mul_nonneg (sub_nonneg.mpr hdiff) hnon]
  have hreal:(e:ℝ)<=(a.choose 2:ℝ)+(b.choose 2:ℝ):=by
   rw [gS,gS]
   nlinarith [show (0:ℝ)<=n by positivity]
  exact_mod_cast hreal
theorem ns (n e:ℕ) (hn:16<=n)
  (hlo:n*n/4+1<=e) (hhi:e<=n.choose 2):
  (max ((largeSize n e).choose 2) ((smallSize n e).choose 2):ℝ)<=
   dJ n e+3*(n:ℝ)*((Nat.sqrt n:ℝ)+2):=by
 let q:=nx n e
 let s:=Nat.sqrt (q+n)
 let r:=Nat.sqrt n
 let a:=largeSize n e
 let b:=smallSize n e
 let x:ℝ:=(e:ℝ)-(n:ℝ)^2/4
 let v:ℝ:=Real.sqrt x
 have hqnat:n*n/4+q=e:=by
  dsimp [q,nx]
  omega
 have hfloor:=m3 n
 have hqeq:((n*n/4:ℕ):ℝ)+q=e:=by exact_mod_cast hqnat
 have hxpos:0<=x:=by
  dsimp [x]
  have hloR:((n*n/4:ℕ):ℝ)+1<=e:=by exact_mod_cast hlo
  linarith [hfloor.2]
 have hvnon:0<=v:=Real.sqrt_nonneg _
 have hv2:v^2=x:=Real.sq_sqrt hxpos
 have hs2:(s:ℝ)^2<=(q:ℝ)+n:=by
  exact_mod_cast Nat.sqrt_le' (q+n)
 have hr2:(r:ℝ)^2<=n:=by
  exact_mod_cast Nat.sqrt_le' n
 have hrUpper:(n:ℝ)+1<=((r:ℝ)+1)^2:=by
  have hnat:n+1<=(r+1)^2:=by
   simpa [r] using Nat.succ_le_of_lt (Nat.lt_succ_sqrt' n)
  exact_mod_cast hnat
 have hqUpper:(q:ℝ)<=x+1:=by
  dsimp [x]
  linarith [hfloor.2]
 have hsnon:(0:ℝ)<=s:=by positivity
 have hrnon:(0:ℝ)<=r:=by positivity
 have hs_compare:(s:ℝ)<=v+r+2:=by
  have haux:(q:ℝ)+n<=(v+r+2)^2:=by
   nlinarith [mul_nonneg hvnon (show (0:ℝ)<=r+2 by positivity)]
  nlinarith
 have hsn:(s:ℝ)<=n:=by
  have hqle:q<=e:=Nat.sub_le _ _
  have hqleR:(q:ℝ)<=e:=by exact_mod_cast hqle
  have heR:(e:ℝ)<=(n.choose 2:ℝ):=by exact_mod_cast hhi
  rw [gS] at heR
  have hnR:(1:ℝ)<=n:=by exact_mod_cast (show 1<=n by omega)
  nlinarith
 have hab:b<=a:=lG n e
 have hchoose:b.choose 2<=a.choose 2:=Nat.choose_le_choose 2 hab
 change max (a.choose 2:ℝ) (b.choose 2:ℝ)<=_
 rw [max_eq_left (show (b.choose 2:ℝ)<=(a.choose 2:ℝ) by exact_mod_cast hchoose)]
 have haNat:a<=n/2+s+2:=by
  dsimp [a,largeSize,q,s]
  exact min_le_right _ _
 have hmNat:2*(n/2)<=n:=by
  have:=Nat.mod_add_div n 2
  omega
 have haUpper:(a:ℝ)<=(n:ℝ)/2+s+2:=by
  have haR:(a:ℝ)<=(n/2:ℕ)+s+2:=by exact_mod_cast haNat
  have hmR:(2:ℝ)*(n/2:ℕ)<=n:=by exact_mod_cast hmNat
  linarith
 have ha2:(a:ℝ)^2<=((n:ℝ)/2+s+2)^2:=by
  nlinarith [mul_nonneg (show 0<=(n:ℝ)/2+s+2-a by linarith)
   (show 0<=(n:ℝ)/2+s+2+a by positivity)]
 have hns:(n:ℝ)*s<=n*v+n*r+2*n:=by
  nlinarith [mul_nonneg (show (0:ℝ)<=n by positivity)
   (show 0<=v+r+2-s by linarith)]
 have hreal:(a.choose 2:ℝ)<=
   dJ n e+3*(n:ℝ)*((r:ℝ)+2):=by
  rw [gS]
  change (a:ℝ)*((a:ℝ)-1)/2<=
   (e:ℝ)/2+(n:ℝ)/2*v+3*(n:ℝ)*((r:ℝ)+2)
  have hnR:(16:ℝ)<=n:=by exact_mod_cast hn
  have hanon:(0:ℝ)<=a:=by positivity
  have hnrnon:(0:ℝ)<=(n:ℝ)*r:=mul_nonneg (by positivity) hrnon
  dsimp only [x] at hv2 hqUpper
  nlinarith only [ha2,hs2,hqUpper,hns,hsn,hv2,hnR,hanon,hnrnon]
 exact hreal
end Erdos809.UpperBound
namespace Erdos809.UpperBound
theorem hZ (k n e a b:ℕ) (hk:3<=k)
  (hab:a+b=n) (he:e<=a.choose 2+b.choose 2)
  (hp:(max (a.choose 2) (b.choose 2):ℝ)<=
   dJ n e+3*(n:ℝ)*((Nat.sqrt n:ℝ)+2))
  (ε:ℝ) (hs:3*(n:ℝ)*((Nat.sqrt n:ℝ)+2)<=ε*(n:ℝ)^2):
  (bx n e (2*k+1):ℝ)<=
   dJ n e+ε*(n:ℝ)^2:=by
 have hPalette:=cL k a b e (by omega) he
 rw [hab] at hPalette
 have hPaletteR:(bx n e (2*k+1):ℝ)<=
   (max (a.choose 2) (b.choose 2):ℝ):=by exact_mod_cast hPalette
 linarith
def gu (k:ℕ):Prop:=
 ∀ ε:ℝ,0< ε->
  ∃ N:ℕ,∀ n:ℕ,N<=n->
   ∀ e:ℕ,n*n/4+1<=e->e<=n.choose 2->
    (bx n e (2*k+1):ℝ)<=
     dJ n e+ε*(n:ℝ)^2
theorem upperDensityFormula (k:ℕ) (hk:3<=k):gu k:=by
 intro ε hε
 obtain ⟨N,hN⟩:=jL ε hε
 refine ⟨max 16 N,?_⟩
 intro n hn e hlo hhi
 exact hZ k n e (largeSize n e) (smallSize n e) hk
  (sizes_add n e) (edge_capacity n e hlo hhi)
  (ns n e (by omega) hlo hhi) ε (hN n (by omega))
end Erdos809.UpperBound
namespace Erdos809.UpperBound
theorem upperDensityFormula_implies_threshold_upper (k:ℕ)
  (h:gu k):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ n:ℕ in Filter.atTop,
    (bx n (n*n/4+1) (2*k+1):ℝ)/
      (n:ℝ)^2<=1/8+ε:=by
 intro ε hε
 obtain ⟨N,hN⟩:=h (ε/2) (by linarith)
 have hmain:∀ᶠ n:ℕ in Filter.atTop,
   dJ n (n*n/4+1)/(n:ℝ)^2< 1/8+ε/2:=
  j2.eventually (eventually_lt_nhds (by linarith))
 filter_upwards [hmain,Filter.eventually_ge_atTop (max 4 N)] with n hmain_n hn
 have hn2:0< (n:ℝ)^2:=by
  have hnpos:0< (n:ℝ):=by exact_mod_cast (show 0< n by omega)
  positivity
 have hbound:=hN n (by omega) (n*n/4+1) (le_refl _)
  (gY n (by omega))
 have hratio:
   (bx n (n*n/4+1) (2*k+1):ℝ)/
     (n:ℝ)^2<=
    dJ n (n*n/4+1)/(n:ℝ)^2+ε/2:=by
  calc
   _<=(dJ n (n*n/4+1)+ε/2*(n:ℝ)^2)/
     (n:ℝ)^2:=div_le_div_of_nonneg_right hbound (le_of_lt hn2)
   _=_:=by
    have hn0:(n:ℝ)≠0:=by
     exact_mod_cast (show n≠0 by omega)
    field_simp [hn0]
 linarith
end Erdos809.UpperBound
namespace Erdos809
open UpperBound
theorem g4:
  ∀ ε:ℝ,0< ε->
   ∀ᶠ n:ℕ in Filter.atTop,
    (br n:ℝ)/(n:ℝ)^2<=1/8+ε:=by
 simpa only [eZ] using
  UpperBound.upperDensityFormula_implies_threshold_upper 3
   (UpperBound.upperDensityFormula 3 (by omega))
theorem ez (n:ℕ) (hn:16<=n):
  ∃ k:ℕ,d3 n k:=by
 let e:=n*n/4+1
 let a:=UpperBound.largeSize n e
 let b:=UpperBound.smallSize n e
 have hab:a+b=n:=UpperBound.sizes_add n e
 have hEnough:e<=
   Nat.card (b7 a b).edgeSet:=by
  rw [gg]
  exact UpperBound.edge_capacity n e (le_refl _)
   (gY n (by omega))
 obtain ⟨H,_,hEdges,C,hRainbow⟩:=
  ff (b7 a b)
   (ca a b) (gB 6 (by omega) a b) hEnough
 have hAdmissible:d3 (a+b) (max (a.choose 2) (b.choose 2)):=
  ⟨H,C,by simpa only [e,hab] using hEdges,hRainbow⟩
 exact ⟨max (a.choose 2) (b.choose 2),hab ▸ hAdmissible⟩
theorem cR (n:ℕ) (hn:16<=n):
  d3 n (br n):=by
 rcases ez n hn with ⟨k,hk⟩
 unfold br
 have hs:({j:ℕ | d3 n j}:Set ℕ).Nonempty:=⟨k,hk⟩
 exact Nat.sInf_mem hs
end Erdos809
namespace Erdos809
theorem cy
  (hLower:∀ ε:ℝ,0< ε->
   ∀ᶠ n:ℕ in Filter.atTop,
    ∀ k:ℕ,d3 n k->
     (1/8-ε)*(n:ℝ)^2<=(k:ℝ)):
  dD:=by
 unfold dD
 apply tendsto_order.mpr
 constructor
 ·intro a ha
  let ε:ℝ:=(1/8-a)/2
  have hε:0< ε:=by dsimp [ε];linarith
  filter_upwards [hLower ε hε,Filter.eventually_ge_atTop 16] with n hnLower hn
  have hnSq:(0:ℝ)< (n:ℝ)^2:=by
   have hnPos:(0:ℝ)< n:=by exact_mod_cast (show 0< n by omega)
   positivity
  have hGap:a< 1/8-ε:=by dsimp [ε];linarith
  have hBound:(1/8-ε)*(n:ℝ)^2<=
    (br n:ℝ):=
   hnLower _ (cR n hn)
  exact (lt_div_iff₀ hnSq).mpr<|
   (mul_lt_mul_of_pos_right hGap hnSq).trans_le hBound
 ·intro a ha
  let ε:ℝ:=(a-1/8)/2
  have hε:0< ε:=by dsimp [ε];linarith
  filter_upwards [g4 ε hε] with n hnUpper
  have hGap:1/8+ε< a:=by dsimp [ε];linarith
  exact hnUpper.trans_lt hGap
end Erdos809
namespace Erdos809
private structure kj (n:ℕ) where
 palette:ℕ
 graph:SimpleGraph (Fin n)
 coloring:graph.EdgeLabeling (Fin palette)
def kj.nG {n:ℕ} (w:kj n):Prop:=
 Nat.card w.graph.edgeSet=n*n/4+1/\
  ab 7 w.graph w.coloring
theorem fp
  (hSequence:
   ∀ (k:ℕ->ℕ) (G:∀ n:ℕ,SimpleGraph (Fin n))
    (C:∀ n:ℕ,(G n).EdgeLabeling (Fin (k n))),
    (∀ᶠ n:ℕ in Filter.atTop,
     Nat.card (G n).edgeSet=n*n/4+1/\
      ab 7 (G n) (C n))->
    ∀ ε:ℝ,0< ε->
     ∀ᶠ n:ℕ in Filter.atTop,
      1/8-ε<=(k n:ℝ)/(n:ℝ)^2):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ n:ℕ in Filter.atTop,
    ∀ k:ℕ,d3 n k->
     (1/8-ε)*(n:ℝ)^2<=(k:ℝ):=by
 classical
 intro ε hε
 by_contra hNoUniversal
 let P (n:ℕ):Prop:=
  ¬ ∀ k:ℕ,d3 n k->
   (1/8-ε)*(n:ℝ)^2<=(k:ℝ)
 have hBadFrequently:∃ᶠ n:ℕ in Filter.atTop,P n:=
  Filter.not_eventually.mp hNoUniversal
 have hTotal (n:ℕ):
   ∃ w:kj n,
    (16<=n->w.nG)/\
    (P n->w.nG/\
     (w.palette:ℝ)< (1/8-ε)*(n:ℝ)^2):=by
  by_cases hBad:P n
  ·have hBadExists:∃ k:ℕ,d3 n k/\
     (k:ℝ)< (1/8-ε)*(n:ℝ)^2:=by
    dsimp [P] at hBad
    push Not at hBad
    exact hBad
   rcases hBadExists with ⟨k,⟨G,C,hEdges,hRainbow⟩,hSmall⟩
   exact ⟨⟨k,G,C⟩,(fun _=> ⟨hEdges,hRainbow⟩),
    (fun _=> ⟨⟨hEdges,hRainbow⟩,hSmall⟩)⟩
  ·by_cases hn:16<=n
   ·rcases ez n hn with
     ⟨k,G,C,hEdges,hRainbow⟩
    exact ⟨⟨k,G,C⟩,(fun _=> ⟨hEdges,hRainbow⟩),
     (fun h=> (hBad h).elim)⟩
   ·exact ⟨⟨1,⊥,fun _=> 0⟩,
     (fun h=> (hn h).elim),(fun h=> (hBad h).elim)⟩
 let W (n:ℕ):kj n:=Classical.choose (hTotal n)
 have hValid:∀ᶠ n:ℕ in Filter.atTop,(W n).nG:=by
  filter_upwards [Filter.eventually_ge_atTop 16] with n hn
  exact (Classical.choose_spec (hTotal n)).1 hn
 have hSequenceBound:∀ᶠ n:ℕ in Filter.atTop,
   1/8-ε<=((W n).palette:ℝ)/(n:ℝ)^2:=by
  apply hSequence (fun n=> (W n).palette)
   (fun n=> (W n).graph) (fun n=> (W n).coloring) ?_ ε hε
  filter_upwards [hValid] with n hn
  exact hn
 obtain ⟨n,hBad,hBound,hn⟩:=
  (hBadFrequently.and_eventually
   (hSequenceBound.and (Filter.eventually_ge_atTop 16))).exists
 have hChosenBad:=(Classical.choose_spec (hTotal n)).2 hBad
 have hnPos:(0:ℝ)< n:=by
  exact_mod_cast (show 0< n by omega)
 have hnSq:(0:ℝ)< (n:ℝ)^2:=by positivity
 have hUpperRatio:((W n).palette:ℝ)/(n:ℝ)^2< 1/8-ε:=
  (div_lt_iff₀ hnSq).2 hChosenBad.2
 exact (not_lt_of_ge hBound) hUpperRatio
theorem f5
  (hSequence:
   ∀ (k:ℕ->ℕ) (G:∀ n:ℕ,SimpleGraph (Fin n))
    (C:∀ n:ℕ,(G n).EdgeLabeling (Fin (k n))),
    (∀ᶠ n:ℕ in Filter.atTop,
     Nat.card (G n).edgeSet=n*n/4+1/\
      ab 7 (G n) (C n))->
    ∀ ε:ℝ,0< ε->
     ∀ᶠ n:ℕ in Filter.atTop,
      1/8-ε<=(k n:ℝ)/(n:ℝ)^2):
  dD:=
 cy
  (fp hSequence)
end Erdos809
namespace Erdos809
open Classical
theorem dO
  (colors:ℕ->ℕ)
  (G:(n:ℕ)->SimpleGraph (Fin n))
  (C:(n:ℕ)->(G n).EdgeLabeling (Fin (colors n)))
  (hcard:∀ᶠ n:ℕ in Filter.atTop,
   Nat.card (G n).edgeSet=n*n/4+1)
  (hRainbow:∀ᶠ n:ℕ in Filter.atTop,
   ab 7 (G n) (C n))
  (hZero:∀ (φ:ℕ->ℕ),StrictMono φ->
   Filter.Tendsto
    (fun j=> NearRegularExtraction.graphDegreeVariance (G (φ j)))
    Filter.atTop (nhds 0)->
   ∀ ε:ℝ,0< ε->
    ∀ᶠ j:ℕ in Filter.atTop,
     (1/8:ℝ)-ε<=
      (colors (φ j):ℝ)/(φ j:ℝ)^2):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ n:ℕ in Filter.atTop,
    (1/8:ℝ)-ε<=(colors n:ℝ)/(n:ℝ)^2:=by
 let V:ℕ->ℝ:=fun n=>
  NearRegularExtraction.graphDegreeVariance (G n)
 have hVnonneg:∀ n:ℕ,0<=V n:=by
  intro n
  unfold V NearRegularExtraction.graphDegreeVariance
   NearRegularExtraction.degreeDeviationEnergy
  positivity
 apply dy
  colors V hVnonneg
 ·intro φ hφ hVφ ε hε
  exact hZero φ hφ hVφ ε hε
 ·intro φ hφ v hv hVφ ε hε
  have hcardφ:∀ᶠ j:ℕ in Filter.atTop,
    Nat.card (G (φ j)).edgeSet=φ j*φ j/4+1:=
   hφ.tendsto_atTop.eventually hcard
  have hRainbowφ:∀ᶠ j:ℕ in Filter.atTop,
    ab 7 (G (φ j)) (C (φ j)):=
   hφ.tendsto_atTop.eventually hRainbow
  have hpositiveφ:∀ᶠ j:ℕ in Filter.atTop,
    0< φ j:=by
   filter_upwards [hφ.tendsto_atTop.eventually
    (Filter.eventually_ge_atTop 1)] with j hj
   omega
  have hWeightedφ:∀ᶠ j:ℕ in Filter.atTop,
    v<=ax (al (G (φ j)))
     (ae (φ j)):=by
   filter_upwards [hVφ,hpositiveφ] with j hj hpos
   rw [←NearRegularExtraction.graphDegreeVariance_eq_weighted
    (G (φ j)) hpos]
   exact hj
  exact cI
   colors G C φ hφ v hv hcardφ hRainbowφ hWeightedφ ε hε
theorem eF
  (colors:ℕ->ℕ)
  (G:(n:ℕ)->SimpleGraph (Fin n))
  (C:(n:ℕ)->(G n).EdgeLabeling (Fin (colors n)))
  (hcard:∀ᶠ n:ℕ in Filter.atTop,
   Nat.card (G n).edgeSet=n*n/4+1)
  (hRainbow:∀ᶠ n:ℕ in Filter.atTop,
   ab 7 (G n) (C n)):
  ∀ ε:ℝ,0< ε->
   ∀ᶠ n:ℕ in Filter.atTop,
    (1/8:ℝ)-ε<=(colors n:ℝ)/(n:ℝ)^2:=by
 apply dO
  colors G C hcard hRainbow
 intro φ hφ hVφ ε hε
 have hcardφ:∀ᶠ j:ℕ in Filter.atTop,
   Nat.card (G (φ j)).edgeSet=φ j*φ j/4+1:=
  hφ.tendsto_atTop.eventually hcard
 have hRainbowφ:∀ᶠ j:ℕ in Filter.atTop,
   ab 7 (G (φ j)) (C (φ j)):=
  hφ.tendsto_atTop.eventually hRainbow
 exact bL
  φ (colors ∘ φ) (fun j=> G (φ j)) (fun j=> C (φ j))
  hφ hVφ hcardφ hRainbowφ ε hε
theorem j6:dD:=by
 apply f5
 intro colors G C hValid
 have hcard:∀ᶠ n:ℕ in Filter.atTop,
   Nat.card (G n).edgeSet=n*n/4+1:=by
  filter_upwards [hValid] with n hn
  exact hn.1
 have hRainbow:∀ᶠ n:ℕ in Filter.atTop,
   ab 7 (G n) (C n):=by
  filter_upwards [hValid] with n hn
  exact hn.2
 exact eF
  colors G C hcard hRainbow
end Erdos809
namespace Erdos809
open OMA.S_erdos_809
theorem iG {n r:ℕ} (G:SimpleGraph (Fin n))
  (hcard:Nat.card G.edgeSet=n*n/4+1)
  (C:G.EdgeLabeling (Fin r)):
  Nonempty (Fin r):=by
 have hpos:0< Nat.card G.edgeSet:=by
  rw [hcard]
  omega
 have hne:Nonempty G.edgeSet:=Finite.card_pos_iff.mp hpos
 obtain ⟨e⟩:=hne
 exact ⟨C e⟩
noncomputable def dC {n r:ℕ} {G:SimpleGraph (Fin n)}
  (C:G.EdgeLabeling (Fin r)) (default:Fin r):Sym2 (Fin n)->Fin r:=
 Function.extend (@Subtype.val (Sym2 (Fin n)) (fun e=> e∈G.edgeSet)) C (fun _=> default)
theorem k7 {n r:ℕ} {G:SimpleGraph (Fin n)}
  (C:G.EdgeLabeling (Fin r)) (default:Fin r) {x y:Fin n} (h:G.Adj x y):
  dC C default s(x,y)=C.get x y h:=by
 unfold dC SimpleGraph.EdgeLabeling.get
 exact Function.extend_val_apply (p:=fun e:Sym2 (Fin n)=> e∈G.edgeSet) h
def gs {n r:ℕ} {G:SimpleGraph (Fin n)}
  (c:Sym2 (Fin n)->Fin r):G.EdgeLabeling (Fin r):=
 fun e=> c e.1
theorem kS {n r:ℕ} {G:SimpleGraph (Fin n)}
  (c:Sym2 (Fin n)->Fin r) {x y:Fin n} (h:G.Adj x y):
  (gs c).get x y h=c s(x,y):=rfl
theorem lP (n r:ℕ):
  d3 n r↔
   ∃ G:SimpleGraph (Fin n),G.edgeSet.ncard=n^2/4+1/\
    ∃ c:Sym2 (Fin n)->Fin r,
     ∀ f:Fin 7->Fin n,IsCycleCopy G f->RainbowCycle c f:=by
 constructor
 ·rintro ⟨G,C,hcard,hRainbow⟩
  refine ⟨G,?_,?_⟩
  ·rw [pow_two]
   exact hcard
  ·have hne:=iG G hcard C
   let default:Fin r:=Classical.choice hne
   classical
   refine ⟨dC C default,?_⟩
   intro f hf
   have hR:=hRainbow f hf.1 hf.2
   have heq:(fun i:Fin 7=> dC C default s(f i,f (i+1)))=
     (fun i:Fin 7=> C.get (f i) (f (i+1)) (hf.2 i)):=by
    funext i
    exact k7 C default (hf.2 i)
   change Function.Injective
    (fun i:Fin 7=> dC C default s(f i,f (i+1)))
   rw [heq]
   exact hR
 ·rintro ⟨G,hcard,c,hRainbow⟩
  refine ⟨G,gs c,?_,?_⟩
  ·rw [pow_two] at hcard
   exact hcard
  ·intro f hf hAdj
   have hcopy:IsCycleCopy G f:=⟨hf,hAdj⟩
   have hR:=hRainbow f hcopy
   have heq:(fun i:Fin 7=> (gs c).get (f i) (f (i+1)) (hAdj i))=
     (fun i:Fin 7=> c s(f i,f (i+1))):=by
    funext i
    exact kS c (hAdj i)
   rw [heq]
   exact hR
theorem lc (n:ℕ):
  chiS n (n^2/4+1) 7=br n:=by
 unfold chiS br
 congr 1
 ext r
 exact (lP n r).symm
open Filter Topology
theorem je
  (hth:Filter.Tendsto (fun n:ℕ=> (br n:ℝ)/(n:ℝ)^2)
   Filter.atTop (nhds ((1:ℝ)/8))):
  Filter.Tendsto
   (fun n:ℕ=> (chiS n (n^2/4+1) 7:ℝ)/((n:ℝ)^2/8))
   Filter.atTop (𝓝 1):=by
 have h8:Filter.Tendsto
   (fun n:ℕ=> 8*((br n:ℝ)/(n:ℝ)^2))
   Filter.atTop (nhds (8*((1:ℝ)/8))):=
  hth.const_mul 8
 have heq:
   (fun n:ℕ=> (chiS n (n^2/4+1) 7:ℝ)/((n:ℝ)^2/8))=ᶠ[Filter.atTop]
    (fun n:ℕ=> 8*((br n:ℝ)/(n:ℝ)^2)):=by
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [lc n]
  have hnR:(n:ℝ)≠0:=by
   exact_mod_cast (ne_of_gt hn)
  field_simp [hnR]
 have hres:=Filter.Tendsto.congr' heq.symm h8
 simpa using hres
theorem mX:
  Filter.Tendsto
   (fun n:ℕ=> (OMA.S_erdos_809.chiS n (n^2/4+1) 7:ℝ)/((n:ℝ)^2/8))
   Filter.atTop (𝓝 1):=by
 have hth:Filter.Tendsto
   (fun n:ℕ=> (br n:ℝ)/(n:ℝ)^2)
   Filter.atTop (nhds ((1:ℝ)/8)):=
  j6
 exact je hth
end Erdos809
theorem OMA.solution:type_of% @OMA.S_erdos_809.main:=by
 exact Erdos809.mX
