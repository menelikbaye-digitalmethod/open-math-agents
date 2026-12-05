import OMAReductions.R_Erdos599_erdos_599_R2_H1_R1
import Mathlib

-- Step Erdos599.erdos_599.R2.H1.R1.H1: hypothesis H1 of reduction Erdos599.erdos_599.R2.H1.R1
-- Credit: @ThatServerGuy

/-!
# Strongly maximal strict path packings in countable graphs

Formalization of the countable Erdős–Menger theorem of R. Aharoni,
*Menger's theorem for countable graphs*, J. Combin. Theory Ser. B 43 (1987),
303–313, DOI 10.1016/0095-8956(87)90006-2, and its finite-exchange consequence.
The countable construction uses the growing tree in Aharoni–Berger,
*Menger's theorem for infinite graphs*, §6 (arXiv:math/0509397);
compare Diestel, *Graph Theory*, §8.4, Lemmas 8.4.5–8.4.7.

`CountablePacking.reserve_source` repeatedly visits each vertex. It adds a
neighbor to a finite connected set only when that vertex lies outside the
current roof (the set separated from the sinks by a maximal wave). If the
union missed all sinks, a residual wave would expose a boundary neighbor
outside every earlier roof. A later visit would have added it. We reserve the
entire finite set, so paths for successive sources have disjoint supports.
After joining them to the initial wave we trim to strict paths. Their separator
vertices charge each inserted path to a distinct deleted path.

The finite Menger, single-vertex deletion, maximal-wave, and gluing arguments
are adapted from PR 88333, commit 114a652ff3aa61f626a056770fe18844ed71c3d8
(Apache-2.0). Its source comments credit the trimming argument to AttaQ and
the wave data and concatenation to dk8827. The finite-choice lemmas are
imported directly from the merged reduction in PR 21488.
-/

section

open _root_ renaming congrArg→ cArg, Disjoint→ Dj, Pairwise→ Pw, DecidableEq→ DecEq, Set→ sT, Finset→ fT
open Set renaming range→ ran, mem_iUnion→ sUn, preimage→ preV, subset_union_right→ sR, subset_union_left→ sL, iUnion_subset→ iU, subset_iUnion→ sI, mem_insert→ mI
open SimpleGraph.Walk renaming support→ wS, support_map→ wMap, support_copy→ wCopy, support_reverse→ wRev, mem_support_append_iff→ wApp, support_append→ wAppend
open List renaming mem_of_mem_tail→ ofTail, mem_singleton→ lSg, mem_cons→ lCs, mem_cons_of_mem→ lCm, mem_toFinset→ lFs, mem_append→ lAp, disjoint_of_nodup_append→ jat, map_dropLast→ jaz, map_tail→ jba, mem_reverse→ jbf, nodup_append→ jbg, nodup_cons→ jbh
open Finset renaming disjoint_left→ fDj, mem_biUnion→ jae, mem_filter→ jag, mem_image→ jah, mem_insert_of_mem→ jai, mem_insert_self→ jaj, mem_toLeft→ jam
open Subtype renaming ext→ sEx
open Or renaming inl→ oIl, inr→ oIr
open Classical renaming byContradiction→ jab, choice→ jac
open Function renaming Injective→ iJ

alias SimpleGraph.Walk.ps:=SimpleGraph.Walk.support_toPath_subset_support
alias SimpleGraph.Walk.sm:=SimpleGraph.Walk.start_mem_support
alias SimpleGraph.Walk.em:=SimpleGraph.Walk.end_mem_support
alias SimpleGraph.Walk.ts:=SimpleGraph.Walk.support_takeUntil_subset_support
alias SimpleGraph.Walk.ds:=SimpleGraph.Walk.support_dropUntil_subset_support
alias SimpleGraph.Walk.endOff:=SimpleGraph.Walk.endpoint_notMem_support_takeUntil
alias SimpleGraph.Walk.mapInd:=SimpleGraph.Walk.map_induce
abbrev UG (V:Type):=SimpleGraph V
open Function (Injective Surjective)
open Subtype (val val_injective)
alias SimpleGraph.Walk.IsPath.nd := SimpleGraph.Walk.IsPath.support_nodup
alias SimpleGraph.Walk.ct := SimpleGraph.Walk.cons_tail_support
alias ⟨dm,dr⟩ := Set.disjoint_left
alias ⟨lm,lr⟩ := List.mem_map
-- Compactness reduction adapted from Erdos599.erdos_599.R2 by @yuka30240.
-- Finite Menger proof and integration for @aliuyar1234.
variable {V:Type}{G:UG V}{A B:Set V}
open SimpleGraph renaming Walk → wk
abbrev DisjointSupports {I:Type} {a b:I->V} (p:∀i,G.Walk (a i) (b i)):=Pw λi j=>Dj {z|z∈wS (p i)} {z|z∈wS (p j)}
noncomputable section
open scoped Classical
open SimpleGraph.Embedding renaming induce→ indEmb
open Sum.inl renaming inj→ ilInj
open Sum.inr renaming inj→ irInj
open Eq renaming subst→ eqSub
open SimpleGraph.Walk renaming isPath_map_iff_of_injective→ mapPath
abbrev SimpleGraph.Walk.ind := @SimpleGraph.Walk.induce
abbrev SimpleGraph.ind := @SimpleGraph.induce
alias Exists.cs := Exists.choose_spec
alias Or.rl := Or.resolve_left
open Set renaming sdiff_subset→ sS
open Finset renaming surj_on_of_inj_on_of_card_le→ sOOIOOCL, card_le_card→ cLC, mem_toRight→ mT'
open Function renaming iterate_succ_apply'→ iSA
open Nat renaming find_spec→ fS, find_min'→ fM
open SimpleGraph.Walk renaming isPath_copy→ iC
open _root_ renaming subset_rfl→ sR'
open List renaming append_nil→ aN, Subset→ Sub, dropLast_subset→ dS
namespace OMA.DJ
abbrev H2 := OMA.R_Erdos599_erdos_599_R2.H2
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
lemma finite_menger:DJ.H2:=by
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
def Unhindered (G:UG V) (A B:sT V):Prop:=
 ∀(T:sT V) (b:T->V) (q:∀t:T,wk G (b t) t.1),
   (∀t,b t∈A)->(∀t,(q t).IsPath)->(∀t,(∀x∈(wS (q t)).tail,x∉A)/\∀x∈(wS (q t)).dropLast,x∉B)->(DisjointSupports q)->(∀u∈A,∀v∈B,∀w:wk G u v,w.IsPath->
    ∃x∈wS w,x∈T)->∀x∈A,∃t,b t=x
def Linked (G:UG V) (A B:sT V):Prop:=
 ∃(b:A->V) (p:∀a:A,wk G a.1 (b a)),
   (∀a,b a∈B)/\(DisjointSupports p)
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
lemma Unhindered.cover {I:Type}
 (k:Unhindered G A B) (a b:I->V) (p:∀i,wk G (a i) (b i))
 (ha:∀i,a i∈A) (n:∀i,(p i).IsPath)
 (r:∀i,(∀x∈(wS (p i)).tail,x∉A)/\∀x∈(wS (p i)).dropLast,x∉B)
 (o:(DisjointSupports p))
 (m:∀x∈A,∀y∈B,∀w:wk G x y,w.IsPath->∃v∈wS w,v∈ran b):∀x∈A,∃i,a i=x:=by
 let c (t:ran b):=t.2.choose;let q (t:ran b):=(p (c t)).copy rfl t.2.cs;have d (t):wS (q t)=wS (p _):=wCopy ..;intro x j;have⟨t,l⟩:=(k _ _ q (λt=>ha _) (λ t=>by simpa[q] using n (c t)) (λt=>d t▸r _)
  (λ{s t} hst=>by
   change Dj {v|v∈wS (q s)} {v|v∈wS (q t)};rw[d,d];exact o (λh=>hst (sEx (s.2.cs.symm.trans ((cArg b h).trans t.2.cs)))))
  m) x j;exact⟨c t,l⟩
lemma Unhindered.rawCover {I:Type} (H:Unhindered G A B) {a t:I->V} (p:∀i,wk G (a i) (t i))
 (ha:∀i,a i∈A) (dis:DisjointSupports p)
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
lemma Unhindered.delete_sources
 (Z:Unhindered G A B) (D:sT V) (hD:D⊆A):
 Unhindered (G.ind Dᶜ) (preV val A) (preV val B):=by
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
def UnhinderedAfter (G:UG V) (A B D:sT V):Prop:=
 Unhindered (G.ind Dᶜ) (preV val A) (preV val B)
open Set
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
lemma Unhindered.augment [DecEq V]
 (W:Unhindered G A B) (M:sT (fT V))
 (S:M⊆Supports G A B) (Q:M.Pairwise Dj)
 {x:V} (T:x∈A) (r:∀s∈M,x∉s):
 ∃D F:fT (fT V),↑D⊆M/\↑F⊆Supports G A B/\(F:sT (fT V)).Pairwise Dj/\(∀d∈M,d∉D->∀s∈F,Dj d s)/\D.card< F.card:=by
 by_contra! e
 choose a ha b hb p hp he using (λ(i:M)=>S i.2)
 have mem (i:M) (z:V):z∈wS (p i)↔z∈i.1:=by
  rw[←he,lFs]
 have P (s) (I:s∈M):s.Nonempty:=by
  let i:M:=⟨s,I⟩;exact⟨a i,(mem i _).1 (p i).sm⟩
 have ⟨f, Y⟩ := OMA.R_Erdos599_erdos_599_R2.global_choices _ M Q
   (OMA.R_Erdos599_erdos_599_R2.finite_choices _ M S P Q e
     (OMA.R_Erdos599_erdos_599_R2.finite_region OMA.ES.finite_menger G A B))
 let t (i:M):=(f i).1;let q (i:M):=(p i).takeUntil _ ((mem i _).2 (f i).2)
 have⟨i,hit⟩:=W.rawCover q ha (λ{i j} ne=>dr λ_ h k=>fDj.1 (Q i.2 j.2 (λe=>ne (sEx e)))
  ((mem i _).1 ((p i).ts _ h)) ((mem j _).1 ((p j).ts _ k))) (by
  intro u N v U w L;have⟨i,hi⟩:=Y ⟨_,u,N,v,U,w,L,rfl⟩;exact⟨t i,lFs.1 hi,i,rfl⟩) T
 exact r i i.2 ((mem i _).1 ((p i).ts _ hit))
end
section
open DJ
lemma Unhindered.GH
 (hu:Unhindered G A B) {v:V}
 (a:(B \{v}:sT V)->V) (p:∀i,wk G (a i) i.1)
 (ha:∀i,a i∈A) (hp:∀i,(p i).IsPath)
 (hd:(DisjointSupports p))
 {x:V} (hx:x∈A) (P:∀i,x∉ wS (p i)):Linked G B A:=by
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
lemma Unhindered.Gt {K:sT V}
  (M:Unhindered G A B)
  (X:∀a∈A,∀b∈B,∀w:wk G a b,w.IsPath->∃z∈wS w,z∈K):
  let R:=(B \K)ᶜ
  Unhindered (G.ind R) (preV val A) (preV val K):=by
 let R:=(B \K)ᶜ;let e:G.ind R ↪g G:=indEmb _;change Unhindered (G.ind R) (preV val A) (preV val K);intro T s q O Q H W C x L;let a (i:T):=(s i).1;let t (i:T):=i.1.1;let p (i:T):wk G (a i) (t i):=(q i).map e.toHom;have d (i):wS (p i)=(wS (q i)).map val:=wMap ..;apply Exists.imp (λi h=>sEx h)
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
def Wave (G:UG V) (A B K:sT V):Prop:=
 ∃(s:K->V) (q:∀k,wk G (s k) k.1),
  (∀k,s k∈A)/\(∀k,(q k).IsPath)/\(∀k,(∀z∈(wS (q k)).tail,z∉A)/\∀z∈(wS (q k)).dropLast,z∉B)/\(DisjointSupports q)/\∀a∈A,∀b∈B,∀w:wk G a b,w.IsPath->∃z∈wS w,z∈K
lemma Hc {K:sT V}
  (o:∀a∈A,∀b∈B,∀w:wk G a b,w.IsPath->∃z∈wS w,z∈K)
  (m:let R:=(B \K)ᶜ;
      Linked (G.ind R) (preV val K) (preV val A)):Wave G A B K:=by
 let R:=(B \K)ᶜ;let e (k:K):(val ⁻¹' K:sT R):=⟨⟨k.1,λh=>h.2 k.2⟩,k.2⟩
 have⟨b,p,hb,M⟩:=m;have r:iJ e:=λ_ _ h=>sEx (cArg (λz=>z.1.1) h)
 let w (k:K):=((p (e k)).reverse.map (indEmb _).toHom).toPath;have n (k:K) {z} (u:z∈wS (w k).1):
   ∃y∈wS (p (e k)),y.1=z:=by
  have D:=((p (e k)).reverse.map (indEmb _).toHom).ps u;rw[wMap,wRev] at D;obtain⟨y,C,rfl⟩:=lm D;exact⟨y,jbf.1 C,rfl⟩
 have l (k:K):∃x∈A,∃q:wk G x k.1,q.IsPath/\wS q ⊆ wS (w k).1/\∀z∈(wS q).tail,z∉A:=
  Cq _ (hb _) (w k).2
 choose x hx q hq hs ht using l
 have c (k:K) {z} (u:z∈wS (q k)):=n k (hs k u);have d:DisjointSupports q:=by
  intro i j E;apply dr;intro z hi L;obtain⟨y,C,rfl⟩:=c i hi;have⟨v,I,F⟩:=c j L;exact dm (M (r.ne E)) C (sEx F▸I)
 refine⟨x,q,hx,hq,λk=>⟨ht k,?_⟩,d,o⟩
 intro z u N;have D:=dS _ u;have⟨y,_,C⟩:=c k D;have H:z∈K:=by by_contra J;exact y.2 (C▸⟨N,J⟩)
 have F:k=⟨z,H⟩:=by
  by_contra s
  exact dm (d s) D (q ⟨z,H⟩).em
 have t:((wS (q k)).dropLast ++ [k.1]).Nodup:=by simpa using(hq k).nd
 exact jat t u (lSg.2 (cArg val F).symm)
lemma Unhindered.wave_of_delete_hindered
 (hu:Unhindered G A B) (v:V)
 (m:¬UnhinderedAfter G A B {v}):∃K,v∈K/\Wave G A B K:=by
 let U:=({v}:sT V)ᶜ;change ¬Unhindered (G.ind U) (preV val A) (preV val B) at m;unfold Unhindered at m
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
lemma Unhindered.of_iso {W:Type}{H:UG W}
 {A B:sT W} (I:Unhindered H A B) (e:G ≃g H):
 Unhindered G (e ⁻¹' A) (e ⁻¹' B):=by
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
lemma delete_insert_iff {D:sT V}{x:V}
 (c:x∉D):
 UnhinderedAfter (G.ind Dᶜ) (preV val A) (preV val B) {⟨x,c⟩}↔
 UnhinderedAfter G A B (insert x D):=by
 let a:G.ind ((insert x D)ᶜ) ≃g (G.ind Dᶜ).ind (({⟨x,c⟩}:sT ↥(Dᶜ))ᶜ):=⟨({
  toFun:=λv=>⟨⟨v.1,λhv=>v.2 (oIr hv)⟩,
   λhe=>v.2 (oIl (cArg val (he)))⟩
  invFun:=λv=>⟨v.1.1,λh=>h.elim
   (λe=>v.2 (sEx e)) (λhv=>v.1.2 hv)⟩
  left_inv:=λ_=>rfl
  right_inv:=λ_=>rfl }),Iff.rfl⟩;exact⟨λh=>Unhindered.of_iso h a,λh=>Unhindered.of_iso h a.symm⟩
lemma Unhindered.boundary_escape {T F:sT V}
 (Y:Unhindered G A B) (hB:Dj T B) (hF:F⊆T)
 {a:V} (ha:a∈A) (E:a∈F) {K:sT ↥(Fᶜ)}
 (n:Wave (G.ind Fᶜ) (preV val A) (preV val B) K):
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
open Set
lemma AN {u v:V}{R:sT V}
  {p:wk G u v} (a:p.IsPath) (h:∀z∈wS p,z∈R):(p.ind R h).IsPath:=
 (mapPath (f:=(indEmb (G:=G) R).toHom)
  (indEmb (G:=G) R).injective).1 ((p.mapInd h).symm▸a)
lemma Ah {u v:V}{R:sT V}
 {p:wk G u v} {h:∀z∈wS p,z∈R} {z:R} (a:z∈wS (p.ind R h)):
 z.1∈wS p:=by
 exact (cArg (λw:wk G u v=>wS w) (p.mapInd h).symm).trans (wMap ..)▸lr ⟨z,a,rfl⟩
def roofed (G:UG V) (B S:sT V):sT V:=
 {u | ∀b∈B,∀w:wk G u b,∃z∈wS w,z∈S}
def essentialVertices (G:UG V) (B S:sT V):sT V:=
 {u|u∈S/\∃b∈B,∃w:wk G u b,∀z∈wS w,z∈S->z=u}
lemma subset_roofed {S:sT V}:
  S⊆roofed G B S:=λz hz _ _ w=>⟨z,w.sm,hz⟩
lemma roofed_subset_essential_roof {S:sT V}:
 roofed G B S⊆roofed G B (essentialVertices G B S):=by
 intro u e b hb w;have⟨z,d,i⟩:=e b hb w;let r:=w.dropUntil z d;have⟨c,h,p,f,only⟩:=AT r.reverse i;exact⟨c,w.ds d (by simpa[r] using f p.em),h,b,hb,p.reverse,λv hv=>only v (by simpa using hv)⟩
lemma path_subset_roof {T:sT V}
 {s:T->V} {q:∀i:T,wk G (s i) i.1} (j:∀i,s i∈A)
 (k:∀i,(q i).IsPath)
 (m:(DisjointSupports q))
 (c:∀a∈A,∀b∈B,∀w:wk G a b,w.IsPath->∃z∈wS w,z∈T)
 (i:T) {z} (d:z∈wS (q i)):z∈roofed G B T:=by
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
 (k:Linked G K A):Wave G A B K:=by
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
lemma Wave.AC {T:sT V}
 (d:Wave G A B T):A⊆roofed G B T:=by
 have⟨_,_,_,_,_,_,a⟩:=d;intro u f v c w;have⟨z,b,e⟩:=a u f v c _ w.toPath.2;exact⟨z,w.ps b,e⟩
lemma BK {T X:sT V}
  (p:A⊆roofed G B T) (R:Wave G A B X):
  let J:=essentialVertices G B (T∪X)
  ∃(t:J->T) (w:∀j:J,wk G (t j).1 j.1),iJ t/\(∀j z,z∈wS (w j)->z∈roofed G B T->z=(t j).1)/\DisjointSupports w:=by
 have⟨b,q,hb,W,_,n,s⟩:=R;let J:=essentialVertices G B (T∪X);have a {z} (E:z∈J) {S:sT V} (sub:S⊆T∪X) (roof:z∈roofed G B S):z∈S:=by
  have⟨_,v,M,w,only⟩:=E;have⟨y,Q,N⟩:=roof v M w;exact only y Q (sub N)▸N
 have g (j:J):∃(t:T) (w:wk G t.1 j.1),
   (∀z∈wS w,z∈roofed G B T->z=t.1)/\((∀z∈wS w,z=j.1)\/∃i:X,i.1=j.1/\wS w ⊆ wS (q i)):=by
  by_cases L:j.1∈T
  ·exact⟨⟨j.1,L⟩,.nil,by simp,oIl (by simp)⟩
  let i:X:=⟨j.1,j.2.1.rl L ⟩;have⟨v,M,r,sub,only⟩:=AT (q i).reverse (p (hb i));have d:j.1∉roofed G B T:=λhr=>L (a j.2 sL hr)
  change ¬(∀b∈B,∀w:wk G j.1 b,∃z∈wS w,z∈T) at d
  push Not at d
  exact⟨⟨v,(by
   by_contra I
   have⟨z,E,w,U⟩:=(show ∃z∈B,∃w:wk G j.1 z,∀k∈wS w,k∉T from by
    simpa[roofed] using d)
   let k:=r.reverse.append w;have⟨c,H,o⟩:=M z E k;rw[show wS k=wS r.reverse ++ (wS w).tail from wAppend ..,lAp] at H;rcases H with H|H
   ·exact I (only c (by simpa using H) (subset_roofed o)▸o)
   ·exact U c (ofTail H) o)⟩,r.reverse,λz E=>only z (by simpa using E),
   oIr ⟨i,rfl,λz E=>by simpa using sub (by simpa using E)⟩⟩
 choose t w clean Ak using g
 have f (i:J) {z} (E:z∈wS (w i)) (F:z∈J):z=i.1:=by
  rcases Ak i with h|⟨j,K,sub⟩
  ·exact h _ E
  have u:=sub E;exact(cArg val (by
   by_contra I
   exact dm (n I) u (q ⟨z,a F sR (path_subset_roof hb W n s j u)⟩).em)).symm.trans K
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
lemma Wave.Cd {T X S:sT V}
 (q:Wave G A B T) (roof:S⊆roofed G B T) (y:Wave G S B X):
 Wave G A B (essentialVertices G B (T∪X)):=by
 let J:=essentialVertices G B (T∪X);have⟨t,w,g,e,h⟩:=BK roof y;have⟨s,p,x,C,_,n,f⟩:=q;have c {i j:J} (d:i≠j) {z} (hi:z∈wS (p (t i))) (k:z∈wS (w j)):False:=by
  exact dm (n (g.ne d)) hi (e j z k (path_subset_roof x C n f _ hi)▸(p (t j)).em)
 let r (j:J):=(p (t j)).append (w j);have a {j:J} {z} (m:z∈wS (r j).reverse):
   z∈wS (p (t j))\/z∈wS (w j):=by
  simpa[r,or_comm] using m
 apply DZ
 ·intro u F v o walk _;apply roofed_subset_essential_roof (S:=T∪X) _ v o walk;intro b o w;have⟨z,m,E⟩:=q.AC F b o w;exact⟨z,m,oIl E⟩
 ·refine⟨λi=>s (t i),λi=>(r i).reverse,λi=>x _,?_⟩
  intro i j d;apply dr;intro z hi k;rcases a hi with hi|hi<;>rcases a k with k|k
  ·exact dm (n (g.ne d)) hi k
  ·exact c d hi k
  ·exact c d.symm k hi
  ·exact dm (h d) hi k
lemma Wave.join {T X:sT V} (a:Wave G A B T) (b:Wave G A B X):
 Wave G A B (essentialVertices G B (T∪X)):=a.Cd a.AC b
open Set
structure WaveFamily (G:UG V) (A:sT V) where
 K:sT V
 s:K->V
 p:∀k,wk G (s k) k.1
 src:∀k,s k∈A
 path:∀k,(p k).IsPath
 Aj:(DisjointSupports p)
def WaveFamily.Ai {S T:sT V}
  (P:WaveFamily G S) (W:WaveFamily G T) (B:sT V):=
 ∀j,(∀v∈wS (W.p j),v∉roofed G B P.K)\/∃i l,wS (W.p j)=wS (P.p i) ++ l/\∀v∈l,v∉roofed G B P.K
lemma WaveFamily.wave {S:sT V}
 (W:WaveFamily G S) (a:S⊆roofed G B W.K):Wave G S B W.K:=by
 apply DZ (λu hu b hb p _=>a hu b hb p)
 refine⟨W.s,λi=>(W.p i).reverse,W.src,?_⟩
 intro i j h;simpa using W.Aj h
lemma Eg {U L:sT V}
 (a:roofed G B L⊆roofed G B (essentialVertices G B U)):
 roofed G B L \L⊆roofed G B (essentialVertices G B U) \essentialVertices G B U:=by
 intro z i;refine⟨a i.1,?_⟩;rintro⟨_,b,hb,p,only⟩;let r:=p.toPath;have⟨c,n,k⟩:=i.1 b hb r.1;have j:c∈wS r.1.reverse:=by simpa using n
 let q:=r.1.reverse.takeUntil c j;have⟨d,m,l⟩:=a (subset_roofed k) b hb q.reverse;have f:d∈wS q:=by simpa using m
 have g:=only d (p.ps (by simpa using r.1.reverse.ts j f)) l.1 ▸f;exact Walk.endOff r.2.reverse j (λe=>i.2 (e▸k)) g
lemma WaveFamily.Dc {S U L:sT V}
 (P:WaveFamily G S) (k:S⊆roofed G B P.K) (v:Wave G U B L)
 (f:U⊆roofed G B P.K):
 ∃N:WaveFamily G S,N.K=essentialVertices G B (P.K∪L)/\(∀z (h:z∈P.K) (n:z∈N.K),wS (P.p ⟨z,h⟩)=wS (N.p ⟨z,n⟩))/\P.Ai N B:=by
 let J:=essentialVertices G B (P.K∪L);have⟨t,w,x,g,u⟩:=BK f v;let q (j:J):=(w j).toPath;let a (j:J):=(wS (q j).1).tail;have d (j:J) {z} (m:z∈a j):z∉roofed G B P.K:=by
  intro A;exact(jbh.1 (by
   rw[show(t j).1::a j=wS (q j).1 from(q j).1.ct];exact(q j).2.nd)).1 (g j z ((w j).ps (ofTail m)) A ▸m)
 let r (j:J):=(P.p (t j)).append (q j).1;have o (j:J):wS (r j)=wS (P.p (t j)) ++ a j:=wAppend ..;have b (i j:J) {z} (h:z∈wS (P.p (t i))) (n:z∈a j):=
  d j n (path_subset_roof P.src P.path P.Aj (λ_ h _ hb p _=>k h _ hb p) _ h)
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
 let j:J:=⟨z,hJ⟩;have eq:=g j z (w j).em (subset_roofed m);have c:=(q j).2.nil_iff_eq.2 eq.symm;have y:t j=⟨z,m⟩:=sEx eq.symm;change wS (P.p _)=wS (r j);rw[o,show a j=[] from by simp[a,Walk.nil_iff_support_eq.1 c],aN,y]
def WaveFamily.Bd {C:sT V}
  (P:WaveFamily G A) (W:WaveFamily G C):Prop:=
 ∀z (b:z∈P.K) (a:z∈W.K),
  wS (P.p ⟨z,b⟩)=wS (W.p ⟨z,a⟩)
lemma WaveFamily.limitFamily {I:Type}
 {S:I->sT V}  (P:∀i,WaveFamily G (S i))
 (r:I->I->Prop) (total:∀i j,r i j∨r j i) (upper:∀i j,∃k,r i k ∧ r j k)
 (n:∀i,S i⊆roofed G B (P i).K) (l:∀i j,r i j->roofed G B (P i).K⊆roofed G B (P j).K)
 (f:∀i j,r i j->∀z,z∈essentialVertices G B (⋃ i,(P i).K)->∀(h:z∈(P i).K) (k:z∈(P j).K),wS ((P i).p ⟨z,h⟩)=wS ((P j).p ⟨z,k⟩)):
 ∃W:WaveFamily G (⋃ i,S i),(⋃ i,S i)⊆roofed G B W.K/\(∀i,roofed G B (P i).K⊆roofed G B W.K)/\(∀i,(P i).Bd W)/\((∀i j,r i j->(P i).Ai (P j) B)->∀i,(P i).Ai W B)/\W.K=essentialVertices G B (⋃ i,(P i).K):=by
 let K:=essentialVertices G B (⋃ i,(P i).K)
 choose c hit using λj:K=>sUn.1 j.2.1
 have a (j:K) (m) (t:r (c j) m):j.1∈(P m).K:=by
  have⟨_,b,hb,p,only⟩:=j.2;have⟨v,r,o⟩:=l _ _ t (subset_roofed (hit j)) b hb p;exact only v r (sUn.2 ⟨m,o⟩)▸o
 let g (j:K):=(P (c j)).p ⟨j.1,hit j⟩;have eq (j:K) (i) (hi:j.1∈(P i).K):wS (g j)=wS ((P i).p ⟨j.1,hi⟩):=by
  rcases total (c j) i with h|h
  ·exact f _ _ h _ j.2 _ _
  ·exact(f _ _ h _ j.2 _ _).symm
 let W:WaveFamily G (⋃ i,S i):={
  K:=K,s:=λj=>(P (c j)).s ⟨j.1,hit j⟩,p:=g
  src:=λj=>sUn.2 ⟨_,(P _).src _⟩,path:=λj=>(P _).path _
  Aj:=by
   intro i j ne;have⟨m,mi,mj⟩:=upper (c i) (c j);rw[eq i m (a i m mi),eq j m (a j m mj)];exact(P m).Aj (λe=>ne (sEx (cArg (λz:(P m).K=>z.1) e))) }
 have d (i):roofed G B (P i).K⊆roofed G B W.K:=by
  intro z q;apply roofed_subset_essential_roof;intro b hb p;have⟨v,r,o⟩:=q b hb p;exact⟨v,r,sUn.2 ⟨i,o⟩⟩
 refine⟨W,iU (λi=>(n i).trans (d i)),d,
  λi z q h=>(eq ⟨z,h⟩ i q).symm,?_,rfl⟩
 intro k i j;rcases total i (c j) with le|le
 ·exact k i _ le _
 ·exact oIr ⟨_,[],by simpa using eq j i (a j i le),by simp⟩
lemma exists_greatest_roof (G:UG V) (A B:sT V):
 ∃T,Wave G A B T/\∀X,Wave G A B X->roofed G B X⊆roofed G B T:=by
 let F:={P:WaveFamily G A // A⊆roofed G B P.K}
 let roof (P:F):=roofed G B P.1.K
 let R (P Q:F):=roof P⊆roof Q ∧ (roof P \ P.1.K)⊆(roof Q \ Q.1.K) ∧ P.1.Bd Q.1
 have trans {P Q U:F} (h:R P Q) (k:R Q U):R P U:=by
  refine⟨h.1.trans k.1,h.2.1.trans k.2.1,λz a b=>?_⟩
  have m:=jab λn=>(k.2.1 ⟨h.1 (subset_roofed a),n⟩).2 b
  exact(h.2.2 z a m).trans (k.2.2 z m b)
 have bound (c:Set F) (hc:IsChain R c):∃P:F,∀Q∈c,R Q P:=by
  by_cases h:c.Nonempty
  swap
  ·exact⟨⟨ ⟨A,val,λ_=>.nil,λj=>j.2,λ_=>by simp,λ{i j} ne=>dr λx a b=>ne (sEx ((lSg.1 a).symm.trans (lSg.1 b)))⟩,subset_roofed⟩,λQ q=>(h ⟨Q,q⟩).elim⟩
  let r (i j:c):=R i.1 j.1
  have total (i j:c):r i j ∨ r j i:=by
   by_cases e:i=j
   ·subst j;exact oIl ⟨sR',sR',λ_ _ _=>rfl⟩
   ·exact hc i.2 j.2 (λn=>e (sEx n))
  have⟨W,cut,rf,agree,_,eq⟩:=WaveFamily.limitFamily (B:=B) (λi:c=>i.1.1) r total (λ(i j:c)=>by
   exact(total i j).elim (λe=>⟨j,e,⟨sR',sR',λ_ _ _=>rfl⟩ ⟩) (λe=>⟨i,⟨sR',sR',λ_ _ _=>rfl⟩,e⟩))
   (λi=>i.1.2) (λ_ _ e=>e.1) (λ_ _ e z _=>e.2.2 z)
  refine⟨⟨ ⟨W.K,W.s,W.p,λj=>iU (λ_=>sR') (W.src j),W.path,W.Aj⟩,(sI (λ_:c=>A) (⟨_,h.some_mem⟩:c)).trans cut ⟩,?_⟩
  ·intro Q q;let i:c:=⟨Q,q⟩;refine⟨rf i,?_,agree i⟩
   change roofed G B Q.1.K \ Q.1.K⊆roofed G B W.K \ W.K
   rw[eq];exact Eg (eq▸rf i)
 have⟨P,maxi⟩:=exists_maximal_of_chains_bounded (r:=R) bound (fun h k=>trans h k)
 refine⟨P.1.K,P.1.wave P.2,λX w=>?_⟩
 have⟨N,eq,bd,_⟩:=P.1.Dc P.2 w P.2
 have incl {K:sT V} (sub:K⊆P.1.K∪X):roofed G B K⊆roofed G B N.K:=by
  rw[eq];intro z q;apply roofed_subset_essential_roof;intro b hb p;have⟨x,m,k⟩:=q b hb p;exact⟨x,m,sub k⟩
 exact(incl sR).trans (maxi ⟨N,P.2.trans (incl sL)⟩ ⟨incl sL,by change roofed G B P.1.K \ P.1.K⊆roofed G B N.K \ N.K;rw[eq];exact Eg (eq▸incl sL),bd⟩).1
def WaveFamily.carrier  (W:WaveFamily G A):
  sT V:={z | ∃k,z∈wS (W.p k)}
def WaveFamily.valid  (W:WaveFamily G A)
  (B D:sT V):Prop:=
 Dj W.carrier D/\∀a∈A,∀b∈B,∀w:wk G a b,
  (∀z∈wS w,z∉D)->∃z∈wS w,z∈W.K
lemma WaveFamily.enlarge {D F:sT V}{W:WaveFamily G A}
  (h:W.valid B D) (c:D⊆F) (d:Dj W.carrier F):W.valid B F:=
 ⟨d,λa ha b hb w avoid=>h.2 a ha b hb w (λz hz hn=>avoid z hz (c hn))⟩
lemma WaveFamily.project {D:sT V}{W:WaveFamily G A}
  (c:W.valid B D):
  let R:=Dᶜ;let X:sT R:=val ⁻¹' W.K
  Wave (G.ind R) (preV val A) (preV val B) X/\∀z:R,z.1∈W.carrier->z∈roofed (G.ind R) (preV val B) X:=by
 let R:=Dᶜ;let X:sT R:=val ⁻¹' W.K;let b:G.ind R ↪g G:=indEmb _;have a (k:W.K) (z) (h:z∈wS (W.p k)):z∈R:=dm c.1 ⟨k,h⟩;let p (k:X):=(W.p ⟨_,k.2⟩).ind R (a _);have path (k:X):(p k).IsPath:=AN (W.path _) _;have q:DisjointSupports p:=by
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
   ((W.p k).mapInd (a k)).symm).trans (wMap ..))▸h);exact path_subset_roof (s:=λi:X=>⟨_,a _ _ (W.p _).sm⟩)
   (λi=>W.src _) path q f j (sEx l▸o)
end
section
open Set
def AU (G:UG V) (B D K:sT V):sT V:=
 {x | ∀b∈B,∀p:wk G x b,(∀z∈wS p,z∉D)->∃z∈wS p,z∈K}
lemma DP {D K:sT V} (x:↥(Dᶜ)):
 x.1∈AU G B D K↔
  x∈roofed (G.ind Dᶜ) (preV val B) (preV val K):=by
 constructor
 ·intro h b hb w;let e:G.ind Dᶜ ↪g G:=indEmb _;have⟨z,a,f⟩:=h b.1 hb (w.map e.toHom) (by
   intro z a;obtain⟨c,_,rfl⟩:=lm (wMap ..▸a);exact c.2)
  obtain⟨v,d,rfl⟩:=lm (wMap ..▸a);exact⟨v,d,f⟩
 ·intro h b hb w ins;have⟨v,d,f⟩:=h _ hb (w.ind Dᶜ ins);exact⟨v.1,Ah d,f⟩
structure ResidualWave (G:UG V) (A B D:sT V) where
 W:WaveFamily G A
 valid:W.valid B D
 dom:∀K,Wave (G.ind Dᶜ) (preV val A) (preV val B) K->roofed (G.ind Dᶜ) (preV val B) K⊆val ⁻¹' AU G B D W.K
def maximalResidualWave (G:UG V) (A B D:sT V):
  ResidualWave G A B D:=jac (by
 have⟨K,w,dom⟩:=exists_greatest_roof (G.ind Dᶜ) (preV val A) (preV val B);have⟨W,a,eq⟩:=(show ∃W:WaveFamily G A,W.valid B D/\W.K=val '' K from by
   have⟨b,q,hb,E,_,H,k⟩:=w;let R:=Dᶜ;let L:sT V:=val '' K;have l (i:L):∃j:K,j.1.1=i.1:=by
    have⟨y,t,m⟩:=i.2;exact⟨⟨y,t⟩,m⟩
   choose d m using l
   have inj:iJ d:=λi j h=>
    sEx ((m i).symm.trans ((cArg (λy:K=>y.1.1) h).trans (m j)))
   let e:G.ind R ↪g G:=indEmb _;let p (i:L):=((q (d i)).map e.toHom).copy rfl (m i);have c (i):wS (p i)=(wS (q _)).map val:=
    (wCopy ..).trans (wMap ..)
   let W:WaveFamily G A:={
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
abbrev ResidualWave.roof {D:sT V}
  (r:ResidualWave G A B D):=AU G B D r.W.K
lemma ResidualWave.carrier_subset_roof {D:sT V}
 (r:ResidualWave G A B D):r.W.carrier⊆r.roof:=by
 intro x a;let v:↥(Dᶜ):=⟨x,dm r.valid.1 a⟩;exact(DP v).2 ((WaveFamily.project r.valid).2 v a)
lemma ResidualWave.enlarge {D E:sT V}
 (s:ResidualWave G A B D) (t:ResidualWave G A B E) (c:D⊆E)
 (d:Dj s.W.carrier E):s.roof⊆t.roof:=by
 intro x f;by_cases e:x∈E
 ·exact λ_ _ w avoid=>(avoid _ w.sm e).elim
 exact t.dom _ (WaveFamily.project (WaveFamily.enlarge s.valid c d)).1 ((DP ⟨x,e⟩).1 (λb hb p avoid=>
  f b hb p (λz hz hd=>avoid z hz (c hd))))
lemma GW {D:sT V}{K J:sT ↥(Dᶜ)}
 (m:D⊆roofed G B (val '' K))
 (e:K⊆roofed (G.ind Dᶜ) (preV val B) J):
 roofed G B (val '' K)⊆roofed G B (val '' J):=by
 intro a ha b hb p;have⟨l,x,i⟩:=ha b hb p;let n:=p.reverse;have d:l∈wS n:=by simpa[n] using x
 let g:=n.takeUntil l d;have⟨c,o,r,h,only⟩:=AT (S:=D∪val '' K) g (oIr i);have j:c∈val '' K:=by
  rcases o with o|o
  ·have⟨v,q,s⟩:=m o b hb r.reverse;exact only v (by simpa using q) (oIr s)▸s
  ·exact o
 obtain⟨A,k,rfl⟩:=j;have f (v) (q:v∈wS r.reverse):v∈Dᶜ:=by
  intro t;exact A.2 (only v (by simpa using q) (oIl t)▸t)
 have⟨z,u,y⟩:=e k ⟨b,f _ r.reverse.em⟩ hb (r.reverse.ind Dᶜ f);exact⟨z.1,by simpa[n] using n.ts d (h (by simpa using Ah u)),z,y,rfl⟩
lemma FE {S T U K:sT V}
 (d:Wave G S B T)
 (a:∀J,Wave G S B J->roofed G B J⊆roofed G B T)
 (c:U⊆roofed G B T) (e:Wave G U B K):roofed G B K⊆roofed G B T:=by
 have f:=d.AC;have⟨s,p,k,l,_,n,_⟩:=d;let W:WaveFamily G S:=⟨T,s,p,k,l,n⟩;have⟨N,eq,_,_⟩:=W.Dc f e c;have g:=eq▸roofed_subset_essential_roof;have left:roofed G B T⊆roofed G B (T∪K):=by
  intro z h b hb q;have⟨v,i,j⟩:=h b hb q;exact⟨v,i,oIl j⟩
 apply Subset.trans _ (a N.K (N.wave (f.trans (left.trans g))));apply Subset.trans _ g;intro z h b hb q;have⟨v,i,m⟩:=h b hb q;exact⟨v,i,oIr m⟩
lemma Wave.Jp {T:sT V}
 (K:sT ↥((roofed G B T \T)ᶜ))
 (c:Wave (G.ind (roofed G B T \T)ᶜ) (preV val T) (preV val B) K):
 Wave G T B (val '' K):=by
 let D:=roofed G B T \T;let R:=Dᶜ;let C:=(val ⁻¹' T:sT R);have eq:val '' C=T:=by
  ext z;exact⟨λ⟨v,o,e⟩=>e▸o,λh=>⟨⟨z,λt=>t.2 h⟩,h,rfl⟩⟩
 have f:D⊆roofed G B (val '' C):=eq▸sS;have d:=GW f c.AC;rw[eq] at d;have⟨s,p,A,_,_,t,_⟩:=c;let F:=val '' K;let a (i:F):K:=⟨i.2.choose,i.2.cs.1⟩;have val (i:F):(a i).1.1=i.1:=i.2.cs.2;let e:G.ind R ↪g G:=indEmb _;let r (i:F):=((p (a i)).map e.toHom).reverse.copy (val i) rfl;have mem (i:F) {z} (x:z∈wS (r i)):∃v∈wS (p (a i)),v.1=z:=by
  have u:=wCopy ..▸x;rw[wRev,jbf,wMap] at u;exact lm u
 apply DZ (λ_ ht b hb q _=>d (subset_roofed ht) b hb q)
 refine⟨_,r,λi=>A _,?_⟩
 intro i j ne;apply dr;intro z hi E;obtain⟨v,o,rfl⟩:=mem i hi;have⟨w,y,m⟩:=mem j E;exact dm (t (λhe=>ne (sEx
  ((val i).symm.trans ((cArg (λk:K=>k.1.1) he).trans (val j)))))) o (sEx m ▸y)
lemma unhindered_beyond_wave {S T:sT V}
 (g:Wave G S B T) (e:T⊆essentialVertices G B T)
 (c:∀J,Wave G S B J->roofed G B J⊆roofed G B T):
 Unhindered (G.ind (roofed G B T \T)ᶜ) (preV val T) (preV val B):=by
 intro K s p n o clean Ae cut x i;let w:Wave (G.ind (roofed G B T \T)ᶜ) (preV val T) (preV val B) K:=
  ⟨s,p,n,o,clean,Ae,cut⟩
 have a:=Wave.Jp K w;have d:=FE g c subset_roofed a;have f:val '' K⊆T:=by
  grind [subset_roofed]
 have⟨_,b,hb,q,only⟩:=e i;have⟨z,m,r⟩:=a.AC i b hb q;have⟨u,h,eq⟩:=r;let k:K:=⟨x,sEx (eq.trans (only z m (f ⟨u,h,eq⟩)))▸h⟩;refine⟨k,?_⟩
 by_contra ne
 exact(clean k).1 x ((p k).end_mem_tail_support_of_ne ne) i
end
end OMA.Web
end

end

namespace CountablePacking

open SimpleGraph OMA.Web

variable {V : Type} {G : SimpleGraph V} {A B : Set V}

/-- A finite connected reservation at a source. Its deletion is unhindered. -/
private structure Reservation (G : SimpleGraph V) (A B : Set V) (a : A) where
  blocked : Set V
  finite : blocked.Finite
  root : a.val ∈ blocked
  only : ∀ v ∈ blocked, v ∈ A → v = a.val
  reaches : ∀ v ∈ blocked, ∃ w : G.Walk a.val v, ∀ z ∈ w.support, z ∈ blocked
  free : UnhinderedAfter G A B blocked

private def pending (G : SimpleGraph V) (A B D : Set V) (v : V) : Prop :=
  v ∉ D ∧ v ∉ A ∧ (∃ u ∈ D, G.Adj u v) ∧ v ∉ (maximalResidualWave G A B D).roof

/-- Outside the maximal residual roof, deleting one more vertex is safe.
Otherwise the single-vertex deletion lemma puts it on a wave, hence in the roof. -/
private theorem insert_free {D : Set V} (hfree : UnhinderedAfter G A B D) {v : V}
    (outside : v ∉ D) (unroofed : v ∉ (maximalResidualWave G A B D).roof) :
    UnhinderedAfter G A B (insert v D) := by
  by_contra h
  let x : ↥(Dᶜ) := ⟨v, outside⟩
  obtain ⟨K, hx, wave⟩ := hfree.wave_of_delete_hindered x (fun hdel => h ((delete_insert_iff outside).mp hdel))
  exact unroofed ((maximalResidualWave G A B D).dom K wave (subset_roofed hx))

private def Reservation.grow {a : A} (r : Reservation G A B a) (v : V)
    (h : pending G A B r.blocked v) : Reservation G A B a where
  blocked := insert v r.blocked
  finite := r.finite.insert v
  root := Set.mem_insert_of_mem _ r.root
  only := by
    rintro z (rfl | hz) hzA
    · exact (h.2.1 hzA).elim
    · exact r.only z hz hzA
  reaches := by
    rintro z (rfl | hz)
    · obtain ⟨u, hu, adj⟩ := h.2.2.1
      obtain ⟨w, hw⟩ := r.reaches u hu
      refine ⟨w.concat adj, ?_⟩
      intro z hz
      rw [Walk.support_concat, List.mem_append] at hz
      rcases hz with old | last
      · exact Set.mem_insert_of_mem _ (hw z old)
      · exact Or.inl (List.mem_singleton.mp last)
    · obtain ⟨w, hw⟩ := r.reaches z hz
      exact ⟨w, fun z hm => Set.mem_insert_of_mem _ (hw z hm)⟩
  free := insert_free r.free h.1 h.2.2.2

/-- At arbitrarily late stages the enumeration revisits each vertex. -/
private theorem fair_schedule [Countable V] [Nonempty V] :
    ∃ visit : ℕ → V, ∀ v n, ∃ m ≥ n, visit m = v := by
  obtain ⟨enum, onto⟩ := exists_surjective_nat V
  refine ⟨fun m => enum (Nat.unpair m).1, ?_⟩
  intro v n
  obtain ⟨k, rfl⟩ := onto v
  exact ⟨Nat.pair k n, Nat.right_le_pair _ _, by simp⟩

/-- Reserve a path to `B` together with finitely many vertices outside the other
sources. The residual web is again unhindered. -/
theorem reserve_source [Countable V] (free : Unhindered G A B) (a : A) :
    ∃ D : Set V, D.Finite ∧ (∀ z ∈ D, z ∈ A → z = a.val) ∧ UnhinderedAfter G A B D ∧
      ∃ b ∈ B, ∃ p : G.Walk a.val b, ∀ v ∈ p.support, v ∈ D := by
  classical
  let _ : Nonempty V := ⟨a.val⟩
  obtain ⟨visit, fair⟩ := fair_schedule (V := V)
  let initial : Reservation G A B a := {
    blocked := {a.val}, finite := Set.finite_singleton _, root := rfl,
    only := fun _ h _ => h,
    reaches := by rintro _ rfl; exact ⟨.nil, by simp⟩,
    free := free.delete_sources _ (Set.singleton_subset_iff.mpr a.property) }
  let next (n : ℕ) (r : Reservation G A B a) :=
    if h : pending G A B r.blocked (visit n) then r.grow (visit n) h else r
  let stage : ℕ → Reservation G A B a := Nat.rec initial next
  let D (n : ℕ) := (stage n).blocked
  have step (n : ℕ) : D (n+1) =
      if pending G A B (D n) (visit n) then insert (visit n) (D n) else D n := by
    change (next n (stage n)).blocked = _
    by_cases h : pending G A B (D n) (visit n) <;> simp [next, D, h, Reservation.grow] at *
  have increasing : Monotone D := monotone_nat_of_le_succ fun n => by
    rw [step]; split
    · exact Set.subset_insert _ _
    · rfl
  let roof (n : ℕ) := (maximalResidualWave G A B (D n)).roof
  have keep (n : ℕ) {z : V} (hz : z ∈ roof n) (hnext : z ∈ D (n+1)) : z ∈ D n := by
    rw [step] at hnext
    split at hnext
    next h =>
      rcases hnext with rfl | old
      · exact (h.2.2.2 hz).elim
      · exact old
    next => exact hnext
  have roofs : Monotone roof := monotone_nat_of_le_succ fun n => by
    apply (maximalResidualWave G A B (D n)).enlarge (maximalResidualWave G A B (D (n+1))) (increasing n.le_succ)
    exact Set.disjoint_left.mpr fun v hv hd =>
      Set.disjoint_left.mp (maximalResidualWave G A B (D n)).valid.1 hv (keep n ((maximalResidualWave G A B (D n)).carrier_subset_roof hv) hd)
  have keep_later {n m : ℕ} (le : n ≤ m) {z : V} (hz : z ∈ roof n) : z ∈ D m → z ∈ D n := by
    induction m, le using Nat.le_induction with
    | base => exact id
    | succ m le ih => exact fun hd => ih (keep m (roofs le hz) hd)
  let T : Set V := ⋃ n, D n
  let finalWave := maximalResidualWave G A B T
  have to_final (n : ℕ) : roof n ⊆ finalWave.roof := by
    apply (maximalResidualWave G A B (D n)).enlarge finalWave (Set.subset_iUnion D n)
    refine Set.disjoint_left.mpr ?_
    intro z hz hT
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hT
    exact Set.disjoint_left.mp (maximalResidualWave G A B (D n)).valid.1 hz
      (keep_later (Nat.le_max_left n m) ((maximalResidualWave G A B (D n)).carrier_subset_roof hz)
        (increasing (Nat.le_max_right n m) hm))
  have reachesB : (T ∩ B).Nonempty := by
    by_contra none
    have disjointB : Disjoint T B := Set.disjoint_left.mpr fun v ht hb => none ⟨v, ht, hb⟩
    obtain ⟨u, hu, x, hxT, hxA, edge, b, hb, w, avoids⟩ :=
      free.boundary_escape disjointB (show T ⊆ T from Set.Subset.rfl) a.property
        (Set.mem_iUnion.mpr ⟨0, (stage 0).root⟩) (WaveFamily.project finalWave.valid).1
    have outside : x ∉ finalWave.roof := by
      intro hx
      obtain ⟨z, hz, hK⟩ := hx b hb w (fun z hm => (avoids z hm).1)
      exact (avoids z hz).2 ⟨⟨z, (avoids z hz).1⟩, hK, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    obtain ⟨m, le, eq⟩ := fair x n
    have pending_x : pending G A B (D m) x :=
      ⟨fun h => hxT (Set.mem_iUnion.mpr ⟨m, h⟩), hxA,
        ⟨u, increasing le hn, edge⟩, fun h => outside (to_final m h)⟩
    apply hxT
    apply Set.mem_iUnion.mpr
    refine ⟨m+1, ?_⟩
    rw [step, eq, if_pos pending_x]
    exact Set.mem_insert _ _
  obtain ⟨b, hT, hb⟩ := reachesB
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hT
  obtain ⟨p, inside⟩ := (stage n).reaches b hn
  exact ⟨D n, (stage n).finite, (stage n).only, (stage n).free, b, hb, p, inside⟩

end CountablePacking

namespace CountablePacking

open SimpleGraph OMA.Web

variable {V : Type} {G : SimpleGraph V} {A B : Set V}

/-- Two successive vertex deletions can be regarded as one deletion in `G`. -/
private theorem combine_deletions (D : Set V) (E : Set ↥(Dᶜ))
    (free : UnhinderedAfter (G.induce Dᶜ) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) E) :
    UnhinderedAfter G A B (D ∪ Subtype.val '' E) := by
  let R := (D ∪ Subtype.val '' E)ᶜ
  let e : G.induce R ≃g (G.induce Dᶜ).induce Eᶜ := {
    toFun := fun v => ⟨⟨v.val, fun h => v.property (Or.inl h)⟩,
      fun h => v.property (Or.inr ⟨_, h, rfl⟩)⟩
    invFun := fun v => ⟨v.val.val, by
      rintro (old | ⟨t, ht, eq⟩)
      · exact v.val.property old
      · exact v.property (Subtype.ext eq ▸ ht)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  exact Unhindered.of_iso free e

/-- Service one vertex, leaving its whole reservation blocked. A vertex outside
the source set or already served does not change the state. -/
private theorem serve_vertex [Countable V] (D : Set V) (free : UnhinderedAfter G A B D) (v : V) :
    ∃ E : Set V, D ⊆ E ∧ UnhinderedAfter G A B E ∧ (v ∈ A → v ∈ E) ∧
      ∀ u ∈ A, u ∈ E → u ∉ D → u = v ∧
        ∃ b ∈ B, ∃ p : G.Walk u b, ∀ z ∈ p.support, z ∈ E \ D := by
  classical
  by_cases todo : v ∈ A \ D
  swap
  · exact ⟨D, Set.Subset.rfl, free, fun h => by_contra fun n => todo ⟨h, n⟩,
      fun _ _ old fresh => (fresh old).elim⟩
  let R := Dᶜ
  let X : Set R := Subtype.val ⁻¹' A
  let Y : Set R := Subtype.val ⁻¹' B
  let a : X := ⟨⟨v, todo.2⟩, todo.1⟩
  obtain ⟨T, _, only, hT, b, hb, p, inside⟩ := reserve_source free a
  let E := D ∪ Subtype.val '' T
  have vE : v ∈ E := Or.inr ⟨a.val, inside _ p.start_mem_support, rfl⟩
  refine ⟨E, Set.subset_union_left, combine_deletions D T hT, fun _ => vE, ?_⟩
  intro u hu huE fresh
  obtain ⟨s, hs, eq⟩ := huE.resolve_left fresh
  have hsource : s.val ∈ A := eq.symm ▸ hu
  have huv : u = v := eq.symm.trans (congrArg Subtype.val (only s hs hsource))
  refine ⟨huv, ?_⟩
  rw [huv]
  let incl : G.induce R ↪g G := Embedding.induce R
  refine ⟨b.val, hb, p.map incl.toHom, ?_⟩
  intro z hz
  have support : (p.map incl.toHom).support = p.support.map Subtype.val := Walk.support_map _ _
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (support ▸ hz)
  exact ⟨Or.inr ⟨t, inside t ht, rfl⟩, t.property⟩

/-- Enumerate the sources. A new path lives entirely in the difference between
two consecutive blocked sets. First service times therefore index disjoint paths. -/
theorem countable_linkage [Countable V] (free : Unhindered G A B) : Linked G A B := by
  classical
  by_cases empty : IsEmpty A
  · exact ⟨Subtype.val, fun _ => .nil, fun a => (empty.false a).elim,
      fun {a} => (empty.false a).elim⟩
  let _ : Nonempty A := not_isEmpty_iff.mp empty
  obtain ⟨visit, onto⟩ := exists_surjective_nat A
  let State := {D : Set V // UnhinderedAfter G A B D}
  have emptyFree : UnhinderedAfter G A B ∅ := free.delete_sources _ (Set.empty_subset _)
  let initial : State := ⟨∅, emptyFree⟩
  choose add grows preserves scheduled paths using
    fun (n : ℕ) (s : State) => serve_vertex s.val s.property (visit n).val
  let stage : ℕ → State := Nat.rec initial (fun n s => ⟨add n s, preserves n s⟩)
  let D (n : ℕ) := (stage n).val
  have monotoneD : Monotone D := monotone_nat_of_le_succ fun n => grows n (stage n)
  have eventually (a : A) : ∃ n, a.val ∈ D (n+1) := by
    obtain ⟨n, rfl⟩ := onto a
    exact ⟨n, scheduled n (stage n) (visit n).property⟩
  let time (a : A) := Nat.find (eventually a)
  have newAt (a : A) : a.val ∈ D (time a + 1) := Nat.find_spec (eventually a)
  have absent (a : A) : a.val ∉ D (time a) := by
    cases h : time a with
    | zero => exact fun impossible => impossible
    | succ n =>
      exact Nat.find_min (eventually a) (show n < time a by omega)
  choose selected b sink p region using fun a : A =>
    paths (time a) (stage (time a)) a.val a.property (newAt a) (absent a)
  have served (a : A) : a = visit (time a) := Subtype.ext (selected a)
  have times : Function.Injective time := fun a c eq =>
    (served a).trans ((congrArg visit eq).trans (served c).symm)
  refine ⟨b, p, sink, ?_⟩
  intro a c ne
  apply Set.disjoint_left.mpr
  intro v ha hc
  rcases lt_or_gt_of_ne (times.ne ne) with h | h
  · exact (region c v hc).2 (monotoneD (Nat.succ_le_of_lt h) (region a v ha).1)
  · exact (region a v ha).2 (monotoneD (Nat.succ_le_of_lt h) (region c v hc).1)

end CountablePacking

namespace CountablePacking

open SimpleGraph

private def StrictSupports {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : Set V) :
    Set (Finset V) :=
  {s | ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧
    (∀ v ∈ p.support, (v ∈ A → v = a) ∧ (v ∈ B → v = b)) ∧ p.support.toFinset = s}

/-- Among paths from `A` to `B` supported on `p`, a shortest one is strict. -/
private theorem trim {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (p : G.Walk a b) (hp : p.IsPath) :
    ∃ s ∈ StrictSupports G A B, s ⊆ p.support.toFinset := by
  classical
  let candidate (k : ℕ) := ∃ u ∈ A, ∃ v ∈ B, ∃ w : G.Walk u v,
    w.IsPath ∧ w.support ⊆ p.support ∧ w.length = k
  have existsLength : ∃ k, candidate k := ⟨_, a, ha, b, hb, p, hp, List.Subset.refl _, rfl⟩
  obtain ⟨u, hu, v, hv, w, hw, hsub, hmin⟩ := Nat.find_spec existsLength
  refine ⟨w.support.toFinset, ⟨u, hu, v, hv, w, hw, ?_, rfl⟩, ?_⟩
  · intro z hz
    constructor
    · intro hzA
      by_contra hne
      have shorter := w.length_dropUntil_lt_length hz hne
      have lower := Nat.find_min' existsLength (show candidate (w.dropUntil z hz).length from
        ⟨z, hzA, v, hv, _, hw.dropUntil hz,
          fun _ h => hsub (w.support_dropUntil_subset_support hz h), rfl⟩)
      omega
    · intro hzB
      by_contra hne
      have shorter := w.length_takeUntil_lt_length hz hne
      have lower := Nat.find_min' existsLength (show candidate (w.takeUntil z hz).length from
        ⟨u, hu, z, hzB, _, hw.takeUntil hz,
          fun _ h => hsub (w.support_takeUntil_subset_support hz h), rfl⟩)
      omega
  · exact fun _ h => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp h))

/-- Choosing a separator vertex on every member of `F` injects `F` into the deleted
members of `M`: two paths charged to the same member meet its unique separator vertex. -/
private theorem exchange_bound {V : Type} [DecidableEq V] {S : Set V}
    {P M : Set (Finset V)}
    (hit : ∀ s ∈ P, ∃ v ∈ S, v ∈ s)
    (covered : ∀ v ∈ S, ∃ m ∈ M, v ∈ m)
    (unique : ∀ m ∈ M, ∀ u ∈ S, u ∈ m → ∀ v ∈ S, v ∈ m → u = v)
    (D F : Finset (Finset V)) (hD : ↑D ⊆ M) (hF : ↑F ⊆ P)
    (disj : (F : Set (Finset V)).Pairwise Disjoint)
    (outside : ∀ d ∈ M, d ∉ D → ∀ s ∈ F, Disjoint d s) : F.card ≤ D.card := by
  classical
  have witness (s : F) : ∃ v ∈ S, v ∈ s.val := hit _ (hF s.property)
  choose mark inCut inPath using witness
  have owner (s : F) : ∃ m : D, mark s ∈ m.val := by
    obtain ⟨m, hm, hmark⟩ := covered _ (inCut s)
    have hmD : m ∈ D := by
      by_contra hnot
      exact Finset.disjoint_left.mp (outside m hm hnot s.val s.property) hmark (inPath s)
    exact ⟨⟨m, hmD⟩, hmark⟩
  choose charge inOwner using owner
  have injective : Function.Injective charge := by
    intro s t heq
    have sameMark : mark s = mark t := unique _ (hD (charge s).property) _ (inCut s)
      (inOwner s) _ (inCut t) (heq ▸ inOwner t)
    by_contra hne
    have hne' : s.val ≠ t.val := fun h => hne (Subtype.ext h)
    exact Finset.disjoint_left.mp (disj s.property t.property hne') (inPath s) (sameMark ▸ inPath t)
  simpa using Fintype.card_le_of_injective charge injective

/-- The root conclusion for this graph yields exactly the `Finset` packing in the step. -/
theorem of_orthogonal {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {ι : Type} {a b : ι → V} (p : ∀ i, G.Walk (a i) (b i)) (S : Set V)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B) (hp : ∀ i, (p i).IsPath)
    (disj : Pairwise fun i j => Disjoint {v | v ∈ (p i).support} {v | v ∈ (p j).support})
    (covered : S ⊆ {v | ∃ i, v ∈ (p i).support})
    (unique : ∀ i, ∃! v, v ∈ S ∧ v ∈ (p i).support)
    (sep : ∀ a ∈ A, ∀ b ∈ B, ∀ q : G.Walk a b, q.IsPath → ∃ v ∈ q.support, v ∈ S) :
    ∃ M : Set (Finset V), M ⊆ StrictSupports G A B ∧ M.Pairwise Disjoint ∧
      ∀ D F : Finset (Finset V), ↑D ⊆ M → ↑F ⊆ StrictSupports G A B →
        (F : Set (Finset V)).Pairwise Disjoint →
        (∀ d ∈ M, d ∉ D → ∀ s ∈ F, Disjoint d s) → F.card ≤ D.card := by
  classical
  choose s strict sub using fun i => trim (ha i) (hb i) (p i) (hp i)
  have hit : ∀ t ∈ StrictSupports G A B, ∃ v ∈ S, v ∈ t := by
    rintro t ⟨x, hx, y, hy, q, hq, _, rfl⟩
    obtain ⟨v, hv, hm⟩ := sep x hx y hy q hq
    exact ⟨v, hm, List.mem_toFinset.mpr hv⟩
  have original {i v} (h : v ∈ s i) : v ∈ (p i).support := List.mem_toFinset.mp (sub i h)
  refine ⟨Set.range s, ?_, ?_, exchange_bound hit ?_ ?_⟩
  · rintro _ ⟨i, rfl⟩; exact strict i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact Finset.disjoint_left.mpr fun {_} hx hy =>
      Set.disjoint_left.mp (disj (fun e => hne (congrArg s e))) (original hx) (original hy)
  · intro v hv
    obtain ⟨i, hvi⟩ := covered hv
    obtain ⟨u, hu, husi⟩ := hit _ (strict i)
    have eq := (unique i).unique (show u ∈ S ∧ u ∈ (p i).support from ⟨hu, original husi⟩)
      (show v ∈ S ∧ v ∈ (p i).support from ⟨hv, hvi⟩)
    exact ⟨s i, ⟨i, rfl⟩, eq ▸ husi⟩
  · rintro _ ⟨i, rfl⟩ u hu hum v hv hvm
    exact (unique i).unique ⟨hu, original hum⟩ ⟨hv, original hvm⟩

end CountablePacking

open SimpleGraph OMA.Web

theorem OMA.solution : OMA.R_Erdos599_erdos_599_R2_H1_R1.H1 := by
  intro V _ G A B countable _ _ _ _ _ _
  classical
  obtain ⟨T, w, greatest⟩ := exists_greatest_roof G A B
  let S := essentialVertices G B (T ∪ T)
  have wave : Wave G A B S := w.join w
  have extendsRoof : roofed G B T ⊆ roofed G B S := by
    intro x hx
    apply roofed_subset_essential_roof (S := T ∪ T)
    simpa using hx
  have essential : S ⊆ essentialVertices G B S := by
    intro x hx
    refine ⟨hx, ?_⟩
    obtain ⟨_, b, hb, q, only⟩ := hx
    exact ⟨b, hb, q, fun v hv hS => only v hv hS.1⟩
  let R : Set V := (roofed G B S \ S)ᶜ
  let X : Set R := Subtype.val ⁻¹' S
  let Y : Set R := Subtype.val ⁻¹' B
  let liftSource (s : S) : X := ⟨⟨s.val, fun h => h.2 s.property⟩, s.property⟩
  have residual : Unhindered (G.induce R) X Y :=
    unhindered_beyond_wave wave essential (fun K hK => (greatest K hK).trans extendsRoof)
  obtain ⟨b, q, sinks, disjointRight⟩ := CountablePacking.countable_linkage residual
  obtain ⟨a, p, sources, simple, _, disjointLeft, separates⟩ := wave
  let incl : G.induce R ↪g G := Embedding.induce R
  let right (s : S) : G.Walk s.val (b (liftSource s)).val := (q (liftSource s)).map incl.toHom
  have rightMem (s : S) {v : V} (hv : v ∈ (right s).support) :
      ∃ t ∈ (q (liftSource s)).support, t.val = v := by
    have support : (right s).support = (q (liftSource s)).support.map Subtype.val :=
      Walk.support_map _ _
    exact List.mem_map.mp (support ▸ hv)
  have rightDisjoint : Pairwise fun s t =>
      Disjoint {v | v ∈ (right s).support} {v | v ∈ (right t).support} := by
    intro s t ne
    apply Set.disjoint_left.mpr
    intro v hs ht
    obtain ⟨u, hu, rfl⟩ := rightMem s hs
    obtain ⟨z, hz, eq⟩ := rightMem t ht
    have different : liftSource s ≠ liftSource t := fun h =>
      ne (Subtype.ext (congrArg (fun i : X => i.val.val) h))
    exact Set.disjoint_left.mp (disjointRight different) hu (Subtype.ext eq ▸ hz)
  let combined (s : S) := (p s).append (right s)
  let paths (s : S) := (combined s).toPath
  have parts (s : S) {v : V} (hv : v ∈ (paths s).val.support) :
      v ∈ (p s).support ∨ v ∈ (right s).support :=
    (Walk.mem_support_append_iff _ _).mp ((combined s).support_toPath_subset_support hv)
  have onRight (s : S) {v : V} (hv : v ∈ (paths s).val.support) (hr : v ∈ R) :
      v ∈ (right s).support := by
    rcases parts s hv with left | rightHit
    · have roof := path_subset_roof sources simple disjointLeft separates s left
      have cut : v ∈ S := by_contra fun no => hr ⟨roof, no⟩
      have eq : (⟨v, cut⟩ : S) = s := by
        by_contra ne
        exact Set.disjoint_left.mp (disjointLeft ne) (p ⟨v, cut⟩).end_mem_support left
      rw [show v = s.val from congrArg Subtype.val eq]
      exact (right s).start_mem_support
    · exact rightHit
  have uniqueCut (s : S) {v : V} (cut : v ∈ S) (hv : v ∈ (paths s).val.support) : v = s.val := by
    let t : S := ⟨v, cut⟩
    by_contra ne
    have diff : s ≠ t := fun eq => ne (congrArg Subtype.val eq.symm)
    exact Set.disjoint_left.mp (rightDisjoint diff)
      (onRight s hv (fun h => h.2 cut)) (right t).start_mem_support
  have hit (s : S) : s.val ∈ (paths s).val.support := by
    obtain ⟨v, hv, cut⟩ := separates _ (sources s) _ (sinks (liftSource s)) _ (paths s).property
    exact uniqueCut s cut hv ▸ hv
  apply CountablePacking.of_orthogonal (fun s => (paths s).val) S sources
    (fun s => sinks (liftSource s)) (fun s => (paths s).property) _ _ _ separates
  · intro s t ne
    apply Set.disjoint_left.mpr
    intro v hs ht
    by_cases hr : v ∈ R
    · exact Set.disjoint_left.mp (rightDisjoint ne) (onRight s hs hr) (onRight t ht hr)
    · have left (i : S) (h : v ∈ (paths i).val.support) : v ∈ (p i).support := by
        apply (parts i h).resolve_right
        intro inPath
        obtain ⟨z, _, rfl⟩ := rightMem i inPath
        exact hr z.property
      exact Set.disjoint_left.mp (disjointLeft ne) (left s hs) (left t ht)
  · exact fun v hv => ⟨⟨v, hv⟩, hit _⟩
  · exact fun s => ⟨s.val, ⟨s.property, hit s⟩, fun v h => uniqueCut s h.1 h.2⟩
