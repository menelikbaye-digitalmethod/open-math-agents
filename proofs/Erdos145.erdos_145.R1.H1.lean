import OMAReductions.R_Erdos145_erdos_145_R1
import Mathlib

/-! Proof of Erdos145.erdos_145.R1.H1: for every alpha in [0, 11/3), the normalized
alpha-th moment of gaps between consecutive squarefree integers converges as x -> infinity.
Combines the Greaves-Harman-Huxley squarefree-free interval bound (adapted from the merged
proof of Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H2.R1.H2 by mattdorman), the dyadic
packing and moment-truncation reductions (adapted from the merged reductions and packing proof
for Erdos145.erdos_145.variants.lt_eleven_thirds by Marcus Buffett), and a direct Mirsky
squarefree-tuple density proof for fixed squarefree gap frequencies. -/

-- Credit: @carterleffen

namespace Erdos145H2Proof
open Finset Filter Set
open scoped Topology
open Real (rpow_add rpow_mul rpow_natCast rpow_neg rpow_one one_le_rpow rpow_le_rpow rpow_le_rpow_of_exponent_le rpow_pos_of_pos rpow_nonneg mul_rpow div_rpow log_le_log log_pow log_rpow log_le_sub_one_of_pos log_two_gt_d9)
private abbrev E := ℝ
private lemma mlr {α:Type*} [Mul α] [Zero α] [Preorder α] [MulPosMono α] {a b c:α} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
private lemma mll {α:Type*} [Mul α] [Zero α] [Preorder α] [PosMulMono α] {a b c:α} (h:b<=c) (ha:0<=a):a*b<=a*c:=mul_le_mul_of_nonneg_left h ha
private lemma dlr {α:Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α] {a b c:α} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
private lemma dll {α:Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α] {a b c:α} (ha:0<=a) (hc:0<c) (h:c<=b):a/b<=a/c:=div_le_div_of_nonneg_left ha hc h
private lemma rpe {x y z:E} (hx:1<=x) (h:y<=z):x^y<=x^z:=rpow_le_rpow_of_exponent_le hx h
private lemma rpl {x y z:E} (hx:0<=x) (hxy:x<=y) (hz:0<=z):x^z<=y^z:=rpow_le_rpow hx hxy hz
private lemma rpn (x:E) (n:ℕ):x^(n:E)=x^n:=rpow_natCast x n
private lemma rpa {x:E} (hx:0<x) (y z:E):x^(y+z)=x^y*x^z:=rpow_add hx y z
private lemma rpm {x:E} (hx:0<=x) (y z:E):x^(y*z)=(x^y)^z:=rpow_mul hx y z
private lemma aon {α:Type*} [AddGroup α] [LinearOrder α] [AddLeftMono α] [AddRightMono α] {a:α} (h:0<=a):|a|=a:=abs_of_nonneg h
private lemma aop {α:Type*} [AddGroup α] [LinearOrder α] [AddLeftMono α] [AddRightMono α] {a:α} (h:0<a):|a|=a:=abs_of_pos h
private lemma ncn {α:Type*} [Semiring α] [PartialOrder α] [IsOrderedRing α] (n:ℕ):(0:α)<=n:=Nat.cast_nonneg n
private lemma lml {α:Type*} [LinearOrder α] (a b:α):a<=max a b:=le_max_left a b
private lemma lmr {α:Type*} [LinearOrder α] (a b:α):b<=max a b:=le_max_right a b
private lemma ltl {α:Type*} [Preorder α] {a b c:α} (h1:a<b) (h2:b<=c):a<c:=lt_of_lt_of_le h1 h2
private lemma ltr {α:Type*} [Preorder α] {a b c:α} (h1:a<=b) (h2:b<=c):a<=c:=le_trans h1 h2
private abbrev rg:=Finset.range
private lemma mf {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α}:a∈s.filter p<->a∈s/\p a:=mem_filter
private lemma mpd {α β:Type*} {s:Finset α} {t:Finset β} {p:α×β}:p∈s×ˢt<->p.1∈s/\p.2∈t:=mem_product
private lemma mfc {α:Type*} [Preorder α] [LocallyFiniteOrder α] {a b x:α}:x∈Finset.Icc a b<->a<=x/\x<=b:=Finset.mem_Icc
private lemma mfo {α:Type*} [Preorder α] [LocallyFiniteOrder α] {a b x:α}:x∈Finset.Ico a b<->a<=x/\x<b:=Finset.mem_Ico
private lemma mfi {α:Type*} [Preorder α] [LocallyFiniteOrder α] {a b x:α}:x∈Finset.Ioo a b<->a<x/\x<b:=Finset.mem_Ioo
private lemma mim {α β:Type*} [DecidableEq β] {f:α->β} {s:Finset α} {b:β}:b∈s.image f<->∃ a∈s,f a=b:=Finset.mem_image
private lemma mrg {n m:ℕ}:m∈Finset.range n<->m<n:=Finset.mem_range
private lemma muv {α:Type*} [Fintype α] (a:α):a∈(Finset.univ:Finset α):=Finset.mem_univ a
private lemma mbu {α β:Type*} [DecidableEq β] {s:Finset α} {t:α->Finset β} {b:β}:b∈s.biUnion t<->∃ a∈s,b∈t a:=Finset.mem_biUnion
private lemma clc {α:Type*} {s t:Finset α} (h:s⊆t):s.card<=t.card:=Finset.card_le_card h
private lemma cii {α β:Type*} [DecidableEq β] (s:Finset α) {f:α->β} (hf:Function.Injective f):(s.image f).card=s.card:=Finset.card_image_of_injective s hf
private lemma djl {α:Type*} {s t:Finset α}:Disjoint s t<->∀ ⦃a⦄,a∈s->a∉t:=Finset.disjoint_left
private lemma oem {α:Type*} [LinearOrder α] (s:Finset α) {n:ℕ} (h:s.card=n) (i:Fin n):s.orderEmbOfFin h i∈s:=Finset.orderEmbOfFin_mem s h i
private lemma sls {ι N:Type*} [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N] {f g:ι->N} {s:Finset ι} (h:∀ i∈s,f i<=g i):∑ i∈s,f i<=∑ i∈s,g i:=Finset.sum_le_sum h
lemma P4 (P:Polynomial E) (n:ℕ):ContDiff E n (fun t=>P.eval t):=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq =>
  simpa [Polynomial.eval_add] using hp.add hq
 | monomial m a =>
  simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow m)
lemma L8 :
  ∀ (k:ℕ) (xs:Fin (k+1)->E) (f:E->E),StrictMono xs -> ContDiffOn E k f (Icc (xs 0) (xs (Fin.last k))) -> (∀ i,f (xs i)=0) -> ∃ ξ∈Icc (xs 0) (xs (Fin.last k)),(1<=k->ξ∈Ioo (xs 0) (xs (Fin.last k)))/\iteratedDeriv k f ξ=0:=by
 intro k
 induction k with
 | zero =>
  intro xs f _ _ h0;refine ⟨xs 0,⟨le_rfl,le_rfl⟩,fun h=>by omega,?_⟩;simpa [iteratedDeriv_zero] using h0 0
 | succ k ih =>
  intro xs f hmono hcd h0
  have q5:∀ i:Fin (k+1),∃ y∈Ioo (xs i.castSucc) (xs i.succ),deriv f y=0:=by
   intro i;have hlt:xs i.castSucc < xs i.succ:=hmono Fin.castSucc_lt_succ
   have hsub:Icc (xs i.castSucc) (xs i.succ)⊆Icc (xs 0) (xs (Fin.last (k+1))):=by
    intro t ht;exact ⟨(hmono.monotone (Fin.zero_le _)).trans ht.1,ht.2.trans (hmono.monotone (Fin.le_last _))⟩
   have q6:ContinuousOn f (Icc (xs i.castSucc) (xs i.succ)) :=(hcd.continuousOn).mono hsub;have heq:f (xs i.castSucc)=f (xs i.succ):=by rw [h0,h0]
   exact exists_deriv_eq_zero hlt q6 heq
  choose ys hys_mem hys_eq using q5
  have q2:StrictMono ys:=by
   intro i j hij;have h1:ys i < xs i.succ:=(hys_mem i).2;have h2:xs j.castSucc < ys j:=(hys_mem j).1
   have hle:i.succ<=j.castSucc:=by
    show (i:ℕ)+1<=(j:ℕ)
    exact hij
   exact lt_trans h1 (lt_of_le_of_lt (hmono.monotone hle) h2)
  have q3:Icc (ys 0) (ys (Fin.last k))⊆Ioo (xs 0) (xs (Fin.last (k+1))):=by
   intro t ht;have hlo:xs 0 < ys 0:=(hys_mem 0).1;have hhi:ys (Fin.last k) < xs (Fin.last (k+1)):=by simpa [Fin.succ_last] using (hys_mem (Fin.last k)).2
   exact ⟨ltl hlo ht.1,lt_of_le_of_lt ht.2 hhi⟩
  have q1:ContDiffOn E k (deriv f) (Icc (ys 0) (ys (Fin.last k))):=by
   have q4:ContDiffOn E ((k+1:ℕ):WithTop ℕ∞) f (Ioo (xs 0) (xs (Fin.last (k+1)))) :=hcd.mono Ioo_subset_Icc_self;have q0:ContDiffOn E k (deriv f) (Ioo (xs 0) (xs (Fin.last (k+1)))) :=q4.deriv_of_isOpen isOpen_Ioo (by norm_cast)
   exact q0.mono q3
  obtain ⟨ξ,hξ_mem,_,hξ_eq⟩:=ih ys (deriv f) q2 q1 hys_eq;have hξ_ioo:ξ∈Ioo (xs 0) (xs (Fin.last (k+1))):=q3 hξ_mem;refine ⟨ξ,Ioo_subset_Icc_self hξ_ioo,fun _=>hξ_ioo,?_⟩;rw [iteratedDeriv_succ'];exact hξ_eq
noncomputable def T9 {k:ℕ} (xs ys:Fin (k+1)->E):E :=∑ j:Fin (k+1),ys j/∏ i∈Finset.univ.erase j,(xs j-xs i)
noncomputable def D6 {k:ℕ} (xs ys:Fin (k+1)->E):Polynomial E := ∑ j:Fin (k+1),Polynomial.C (ys j/∏ i∈Finset.univ.erase j,(xs j-xs i)) * ∏ i∈Finset.univ.erase j,(Polynomial.X-Polynomial.C (xs i))
lemma P5 {k:ℕ} (xs ys:Fin (k+1)->E)
  (hinj:Function.Injective xs) (m:Fin (k+1)) :
  (D6 xs ys).eval (xs m)=ys m:=by
 unfold D6;rw [Polynomial.eval_finsetSum];rw [Finset.sum_eq_single m]
 ·
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod]
  have hne:(∏ i∈Finset.univ.erase m,(xs m-xs i))≠0:=by
   apply Finset.prod_ne_zero_iff.mpr;intro i hi;exact sub_ne_zero.mpr (fun h=>(Finset.ne_of_mem_erase hi) (hinj h).symm)
  have q2:(∏ i∈Finset.univ.erase m,(Polynomial.X-Polynomial.C (xs i)).eval (xs m)) = ∏ i∈Finset.univ.erase m,(xs m-xs i):=by
   apply prod_congr rfl;intro i _;simp
  rw [q2,div_mul_cancel₀ _ hne]
 ·
  intro j _ hjm;rw [Polynomial.eval_mul,Polynomial.eval_prod];have q0:m∈Finset.univ.erase j:=mem_erase.mpr ⟨hjm.symm,muv _⟩
  have q1:(∏ i∈Finset.univ.erase j,(Polynomial.X-Polynomial.C (xs i)).eval (xs m))=0:=by
   apply Finset.prod_eq_zero q0;simp
  rw [q1,mul_zero]
 · intro hm;exact (hm (muv m)).elim
lemma L2 {k:ℕ} (xs ys:Fin (k+1)->E) :
  (D6 xs ys).natDegree<=k:=by
 unfold D6;apply (Polynomial.natDegree_sum_le _ _).trans;rw [Finset.fold_max_le];refine ⟨Nat.zero_le k,?_⟩;intro j _;apply (Polynomial.natDegree_mul_le).trans;rw [Polynomial.natDegree_C,zero_add];apply (Polynomial.natDegree_prod_le _ _).trans
 calc
  ∑ i∈Finset.univ.erase j,(Polynomial.X-Polynomial.C (xs i)).natDegree
    <= ∑ _i∈Finset.univ.erase j,1:=by
   apply sls;intro i _;rw [Polynomial.natDegree_X_sub_C]
  _ = (Finset.univ.erase j).card:=by simp
  _ = k:=by simp
lemma S9 {k:ℕ} (xs ys:Fin (k+1)->E) :
  (D6 xs ys).coeff k=T9 xs ys:=by
 unfold D6 T9;rw [Polynomial.finsetSum_coeff];apply sum_congr rfl;intro j _;rw [Polynomial.coeff_C_mul];let Pj:=∏ i∈Finset.univ.erase j,(Polynomial.X-Polynomial.C (xs i))
 have q0:Pj.Monic :=Polynomial.monic_prod_of_monic _ _ (fun i _=>Polynomial.monic_X_sub_C _)
 have hdeg:Pj.natDegree=k:=by
  dsimp [Pj];rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _=>Polynomial.monic_X_sub_C _)];simp
 have q1:Pj.coeff k=1:=by
  have q2:Pj.coeff Pj.natDegree=1:=q0.leadingCoeff;rwa [hdeg] at q2
 change (ys j/∏ i∈Finset.univ.erase j,(xs j-xs i))*Pj.coeff k=_;rw [q1,mul_one]
lemma Q2 {k:ℕ} (xs ys:Fin (k+1)->E)
  (hinj:Function.Injective xs) (P:Polynomial E)
  (hdeg:P.natDegree<=k) (heval:∀ i,P.eval (xs i)=ys i) :
  P=D6 xs ys:=by
 let Q:=P-D6 xs ys
 by_contra hne
 have q3:Q≠0:=sub_ne_zero.mpr hne;have q4:Q.natDegree<=k :=(Polynomial.natDegree_sub_le _ _).trans (max_le hdeg (L2 xs ys))
 have q0:(Finset.univ.image xs)⊆Q.roots.toFinset:=by
  intro x hx;rcases mim.mp hx with ⟨i,_,rfl⟩;rw [Multiset.mem_toFinset,Polynomial.mem_roots q3,Polynomial.IsRoot];simp [Q,heval i,P5 xs ys hinj i]
 have q2:(Finset.univ.image xs).card=k+1:=by rw [cii _ hinj,Finset.card_fin]
 have q1:Q.roots.toFinset.card<=Q.natDegree :=(Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q);have hle:=(clc q0).trans q1;omega
lemma L1 (P:Polynomial E) (k:ℕ) (hdeg:P.natDegree<=k) (x:E) :
  iteratedDeriv k (fun t=>P.eval t) x=(k.factorial:E)*P.coeff k:=by
 induction k generalizing P x with
 | zero =>
  rw [iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,one_mul];rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)];simp
 | succ k ih =>
  rw [iteratedDeriv_succ']
  have q0:deriv (fun t=>P.eval t)=fun t=>(Polynomial.derivative P).eval t:=by
   ext t;exact (P.hasDerivAt t).deriv
  rw [q0]
  have hdeg':(Polynomial.derivative P).natDegree<=k:=by
   have:=Polynomial.natDegree_derivative_le P
   omega
  rw [ih (Polynomial.derivative P) hdeg' x,Polynomial.coeff_derivative];rw [Nat.factorial_succ];push_cast;ring
lemma D7 {k:ℕ} {f:E->E} {ξ:E}
  (hf:ContDiffAt E ((k+1:ℕ):WithTop ℕ∞) f ξ) :
  ContDiffAt E k (deriv f) ξ:=by
 obtain ⟨u,hu_mem,hcd_u⟩:=hf.contDiffOn (m:=k+1) le_rfl (by simp);obtain ⟨v,hv_sub,hv_open,hξ_v⟩:=mem_nhds_iff.mp hu_mem;have q0:ContDiffOn E ((k+1:ℕ):WithTop ℕ∞) f v:=hcd_u.mono hv_sub
 have q1:ContDiffOn E k (deriv f) v:=q0.deriv_of_isOpen hv_open (by norm_cast);exact q1.contDiffAt (hv_open.mem_nhds hξ_v)
lemma L4 {k:ℕ} {f g:E->E} {ξ:E}
  (hf:ContDiffAt E k f ξ) (hg:ContDiffAt E k g ξ) :
  iteratedDeriv k (fun t=>f t-g t) ξ=iteratedDeriv k f ξ-iteratedDeriv k g ξ:=by
 induction k generalizing f g ξ with
 | zero=>simp [iteratedDeriv_zero]
 | succ k ih =>
  rw [iteratedDeriv_succ',iteratedDeriv_succ',iteratedDeriv_succ']
  have q0:∀ᶠ t in 𝓝 ξ,deriv (fun s=>f s-g s) t=deriv f t-deriv g t:=by
   filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with t hft hgt
   have hfd:DifferentiableAt E f t:=hft.differentiableAt (by simp);have hgd:DifferentiableAt E g t:=hgt.differentiableAt (by simp);exact deriv_sub hfd hgd
  rw [Filter.EventuallyEq.iteratedDeriv_eq k q0];exact ih (D7 hf) (D7 hg)
theorem L0 {k:ℕ} (hk:1<=k) (xs:Fin (k+1)->E) (f:E->E)
  (hmono:StrictMono xs)
  (hcd:ContDiffOn E k f (Icc (xs 0) (xs (Fin.last k)))) :
  ∃ ξ∈Ioo (xs 0) (xs (Fin.last k)),T9 xs (f ∘ xs)=iteratedDeriv k f ξ/(k.factorial:E):=by
 let P:=D6 xs (f ∘ xs);let F:=fun t=>f t-P.eval t;have q5:ContDiffOn E k (fun t=>P.eval t) (Icc (xs 0) (xs (Fin.last k))) :=(P4 P k).contDiffOn;have q6:ContDiffOn E k F (Icc (xs 0) (xs (Fin.last k))):=hcd.sub q5
 have q1:∀ i,F (xs i)=0:=by
  intro i;dsimp [F,P];rw [P5 xs (f ∘ xs) hmono.injective i];simp
 obtain ⟨ξ,_,hξ_ioo_fn,hξ_eq⟩:=L8 k xs F hmono q6 q1;have hξ_ioo:ξ∈Ioo (xs 0) (xs (Fin.last k)):=hξ_ioo_fn hk;have q2:ContDiffAt E k f ξ :=hcd.contDiffAt (Icc_mem_nhds hξ_ioo.1 hξ_ioo.2)
 have q3:ContDiffAt E k (fun t=>P.eval t) ξ :=(P4 P k).contDiffAt;have hsub:=L4 q2 q3;rw [hsub] at hξ_eq;have q0:=L1 P k (L2 xs (f ∘ xs)) ξ
 rw [S9] at q0;rw [q0] at hξ_eq;refine ⟨ξ,hξ_ioo,?_⟩;have q4:(k.factorial:E)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k);field_simp [q4];linarith
def T7 {k:ℕ} (xs:Fin (k+1)->ℤ):ℤ :=∏ i:Fin (k+1),∏ j∈Finset.univ.filter (fun j=>i < j),(xs j-xs i)
def T8 {k:ℕ} (xs:Fin (k+1)->ℤ) (j:Fin (k+1)):ℤ := ∏ a∈Finset.univ.erase j,∏ b∈(Finset.univ.erase j).filter (fun b=>a < b),(xs b-xs a)
lemma K5 {k:ℕ} (xs:Fin (k+1)->ℤ) (hmono:StrictMono xs) :
  0 < T7 xs:=by
 unfold T7;apply prod_pos;intro i _;apply prod_pos;intro j hj;exact sub_pos.mpr (hmono (mf.mp hj).2)
lemma H7 {k:ℕ} (xs:Fin (k+1)->ℤ) (hmono:StrictMono xs)
  (j:Fin (k+1)) :
  0 < T8 xs j:=by
 unfold T8;apply prod_pos;intro a _;apply prod_pos;intro b hb;exact sub_pos.mpr (hmono (mf.mp hb).2)
lemma L9 {k:ℕ} (xs:Fin (k+1)->ℤ) (j:Fin (k+1)) :
  ∃ s:ℤ,(s=1\/s=-1) /\ T7 xs = s*(∏ i∈Finset.univ.erase j,(xs j-xs i))*T8 xs j:=by
 let pairs:=(Finset.univ:Finset (Fin (k+1) × Fin (k+1))).filter (fun p=>p.1 < p.2)
 have q7:T7 xs=∏ p∈pairs,(xs p.2-xs p.1):=by
  unfold T7;rw [Finset.prod_sigma'];refine Finset.prod_bij (fun p _=>(p.1,p.2)) ?_ ?_ ?_ ?_
  ·
   intro p hp;simp only [Finset.mem_sigma,muv,mf,true_and] at hp;exact mf.mpr ⟨muv _,hp⟩
  ·
   intro p₁ _ p₂ _ h;cases p₁;cases p₂;cases h;rfl
  ·
   intro p hp;refine ⟨⟨p.1,p.2⟩,?_,rfl⟩;simp only [Finset.mem_sigma,muv,mf,true_and];exact (mf.mp hp).2
  · intro p _;rfl
 have q6:T8 xs j = ∏ p∈pairs.filter (fun p=>p.1≠j/\p.2≠j),(xs p.2-xs p.1):=by
  unfold T8;rw [Finset.prod_sigma'];refine Finset.prod_bij (fun p _=>(p.1,p.2)) ?_ ?_ ?_ ?_
  ·
   intro p hp;simp only [Finset.mem_sigma,mem_erase,mf,muv,and_true] at hp;exact mf.mpr ⟨mf.mpr ⟨muv _,hp.2.2⟩,hp.1,hp.2.1⟩
  ·
   intro p₁ _ p₂ _ h;cases p₁;cases p₂;cases h;rfl
  ·
   intro p hp;have hp1:=mf.mp hp;have hp2:=mf.mp hp1.1;refine ⟨⟨p.1,p.2⟩,?_,rfl⟩;simp only [Finset.mem_sigma,mem_erase,mf,muv,and_true];exact ⟨hp1.2.1,hp1.2.2,hp2.2⟩
  · intro p _;rfl
 have q5:pairs = (pairs.filter (fun p=>p.1≠j/\p.2≠j)) ∪
   (pairs.filter (fun p=>p.1=j\/p.2=j)):=by
  ext p;simp only [Finset.mem_union,mf];tauto
 have q8:Disjoint (pairs.filter (fun p=>p.1≠j/\p.2≠j))
   (pairs.filter (fun p=>p.1=j\/p.2=j)):=by
  rw [disjoint_filter];intro p _ h1 h2;tauto
 let P1:=pairs.filter (fun p=>p.2=j);let P2:=pairs.filter (fun p=>p.1=j)
 have q4:pairs.filter (fun p=>p.1=j\/p.2=j)=P1∪P2:=by
  ext p;simp only [P1,P2,Finset.mem_union,mf];tauto
 have q1:Disjoint P1 P2:=by
  rw [disjoint_filter];intro p hp h2 h1;have hlt:=(mf.mp hp).2;rw [h1,h2] at hlt;exact lt_irrefl _ hlt
 have q3:(∏ p∈P1,(xs p.2-xs p.1)) = ∏ i∈(Finset.univ.erase j).filter (fun i=>i < j),(xs j-xs i):=by
  refine Finset.prod_bij (fun p _=>p.1) ?_ ?_ ?_ ?_
  ·
   intro p hp;have hp':=mf.mp hp;have hlt:=(mf.mp hp'.1).2;rw [hp'.2] at hlt;exact mf.mpr ⟨mem_erase.mpr ⟨ne_of_lt hlt,muv _⟩,hlt⟩
  ·
   intro p₁ hp₁ p₂ hp₂ h;exact Prod.ext h ((mf.mp hp₁).2.trans (mf.mp hp₂).2.symm)
  ·
   intro i hi;have hi':=mf.mp hi;refine ⟨(i,j),mf.mpr ⟨mf.mpr ⟨muv _,hi'.2⟩,rfl⟩,rfl⟩
  ·
   intro p hp;rw [(mf.mp hp).2]
 have q2:(∏ p∈P2,(xs p.2-xs p.1)) = (-1:ℤ)^((Finset.univ.erase j).filter (fun i=>j < i)).card * ∏ i∈(Finset.univ.erase j).filter (fun i=>j < i),(xs j-xs i):=by
  have w0:(∏ p∈P2,(xs p.2-xs p.1)) = ∏ i∈(Finset.univ.erase j).filter (fun i=>j < i),(xs i-xs j):=by
   refine Finset.prod_bij (fun p _=>p.2) ?_ ?_ ?_ ?_
   ·
    intro p hp;have hp':=mf.mp hp;have hlt:=(mf.mp hp'.1).2;rw [hp'.2] at hlt;exact mf.mpr ⟨mem_erase.mpr ⟨ne_of_gt hlt,muv _⟩,hlt⟩
   ·
    intro p₁ hp₁ p₂ hp₂ h;exact Prod.ext ((mf.mp hp₁).2.trans (mf.mp hp₂).2.symm) h
   ·
    intro i hi;have hi':=mf.mp hi;refine ⟨(j,i),mf.mpr ⟨mf.mpr ⟨muv _,hi'.2⟩,rfl⟩,rfl⟩
   ·
    intro p hp;rw [(mf.mp hp).2]
  rw [w0];have q9:∀ i,xs i-xs j=(-1:ℤ)*(xs j-xs i):=fun i=>by ring
  simp_rw [q9,Finset.prod_mul_distrib,Finset.prod_const]
 have q0:(∏ i∈Finset.univ.erase j,(xs j-xs i)) = (∏ i∈(Finset.univ.erase j).filter (fun i=>i < j),(xs j-xs i)) * (∏ i∈(Finset.univ.erase j).filter (fun i=>j < i),(xs j-xs i)):=by
  rw [← Finset.prod_union]
  ·
   congr 1;ext i;simp only [Finset.mem_union,mf,mem_erase,muv,and_true];constructor
   ·
    intro hne;rcases lt_or_gt_of_ne hne with h | h
    · left;exact ⟨hne,h⟩
    · right;exact ⟨hne,h⟩
   · rintro (⟨hne,_⟩ | ⟨hne,_⟩) <;> exact hne
  ·
   rw [disjoint_filter];intro i _ h1 h2;exact lt_asymm h1 h2
 refine ⟨(-1:ℤ)^((Finset.univ.erase j).filter (fun i=>j < i)).card,neg_one_pow_eq_or _ _,?_⟩;rw [q7,q5,Finset.prod_union q8,← q6,q4,Finset.prod_union q1,q3,q2,q0];ring
private lemma B6 (k:ℕ) :
  ((Finset.univ:Finset (Fin (k+1) × Fin (k+1))).filter (fun p=>p.1 < p.2)).card = k*(k+1)/2:=by
 let pairs:=(Finset.univ:Finset (Fin (k+1) × Fin (k+1))).filter (fun p=>p.1 < p.2)
 have h1:pairs.card=∑ j:Fin (k+1),(j:ℕ):=by
  have:pairs=Finset.univ.biUnion (fun j:Fin (k+1) =>
    (Finset.univ.filter (fun i:Fin (k+1)=>i < j)).image (fun i=>(i,j))):=by
   ext ⟨a,b⟩;simp only [pairs,mf,muv,true_and,mbu,mim];constructor
   · intro h;exact ⟨b,a,h,rfl⟩
   · rintro ⟨_,a',h,heq⟩;cases heq;exact h
  rw [this,card_biUnion]
  ·
   apply sum_congr rfl;intro j _;rw [cii _ (fun a b h=>(Prod.mk.inj h).1)]
   trans (rg (j:ℕ)).card
   ·
    refine Finset.card_bij (fun i _=>(i:ℕ)) ?_ ?_ ?_
    · intro i hi;exact mrg.mpr (mf.mp hi).2
    · intro i₁ _ i₂ _ h;exact Fin.ext h
    ·
     intro m hm;have hm':=mrg.mp hm;refine ⟨⟨m,lt_trans hm' j.isLt⟩,mf.mpr ⟨muv _,hm'⟩,rfl⟩
   · exact card_range _
  ·
   intro j₁ _ j₂ _ hne;change Disjoint _ _;rw [djl];intro p hp1 hp2;rcases mim.mp hp1 with ⟨_,_,rfl⟩;rcases mim.mp hp2 with ⟨_,_,heq⟩;exact hne (Prod.mk.inj heq).2.symm
 rw [h1,Fin.sum_univ_eq_sum_range (fun n=>n) (k+1),Finset.sum_range_id];simp [Nat.mul_comm]
lemma G4 {k:ℕ} (xs:Fin (k+1)->ℤ) (hmono:StrictMono xs) :
  T7 xs<=(xs (Fin.last k)-xs 0)^(k*(k+1)/2):=by
 let pairs:=(Finset.univ:Finset (Fin (k+1) × Fin (k+1))).filter (fun p=>p.1 < p.2)
 have q0:T7 xs=∏ p∈pairs,(xs p.2-xs p.1):=by
  unfold T7;rw [Finset.prod_sigma'];refine Finset.prod_bij (fun p _=>(p.1,p.2)) ?_ ?_ ?_ ?_
  ·
   intro p hp;simp only [Finset.mem_sigma,muv,mf,true_and] at hp;exact mf.mpr ⟨muv _,hp⟩
  ·
   intro p₁ _ p₂ _ h;cases p₁;cases p₂;cases h;rfl
  ·
   intro p hp;refine ⟨⟨p.1,p.2⟩,?_,rfl⟩;simp only [Finset.mem_sigma,muv,mf,true_and];exact (mf.mp hp).2
  · intro p _;rfl
 have hcard:pairs.card=k*(k+1)/2:=B6 k;rw [q0,← hcard,← Finset.prod_const];apply Finset.prod_le_prod
 ·
  intro p hp;exact le_of_lt (sub_pos.mpr (hmono (mf.mp hp).2))
 ·
  intro p _;have h1:xs 0<=xs p.1:=hmono.monotone (Fin.zero_le _);have h2:xs p.2<=xs (Fin.last k):=hmono.monotone (Fin.le_last _);omega
lemma M7 {k:ℕ} (xs:Fin (k+1)->ℤ) (hmono:StrictMono xs)
  (j:Fin (k+1)) :
  T8 xs j<=(xs (Fin.last k)-xs 0)^(k*(k-1)/2):=by
 let allp:=(Finset.univ:Finset (Fin (k+1) × Fin (k+1))).filter (fun p=>p.1 < p.2);let pairs:=allp.filter (fun p=>p.1≠j/\p.2≠j)
 have q2:T8 xs j=∏ p∈pairs,(xs p.2-xs p.1):=by
  unfold T8;rw [Finset.prod_sigma'];refine Finset.prod_bij (fun p _=>(p.1,p.2)) ?_ ?_ ?_ ?_
  ·
   intro p hp;simp only [Finset.mem_sigma,mem_erase,mf,muv,and_true] at hp;exact mf.mpr ⟨mf.mpr ⟨muv _,hp.2.2⟩,hp.1,hp.2.1⟩
  ·
   intro p₁ _ p₂ _ h;cases p₁;cases p₂;cases h;rfl
  ·
   intro p hp;have hp1:=mf.mp hp;have hp2:=mf.mp hp1.1;refine ⟨⟨p.1,p.2⟩,?_,rfl⟩;simp only [Finset.mem_sigma,mem_erase,mf,muv,and_true];exact ⟨hp1.2.1,hp1.2.2,hp2.2⟩
  · intro p _;rfl
 have hcard:pairs.card=k*(k-1)/2:=by
  have q6:allp.card=pairs.card+(allp.filter (fun p=>p.1=j\/p.2=j)).card:=by
   rw [← Finset.card_union_of_disjoint]
   ·
    congr 1;ext p;simp only [pairs,Finset.mem_union,mf];tauto
   · rw [disjoint_filter];intro p _ h1 h2;tauto
  have q5:(allp.filter (fun p=>p.1=j\/p.2=j)).card=k:=by
   trans (Finset.univ.erase j).card
   ·
    refine Finset.card_bij (fun p _=>if p.1=j then p.2 else p.1) ?_ ?_ ?_
    ·
     intro p hp;have hp1:=mf.mp hp;have hlt:=(mf.mp hp1.1).2;split_ifs with h
     · rw [h] at hlt;exact mem_erase.mpr ⟨ne_of_gt hlt,muv _⟩
     ·
      rcases hp1.2 with h1 | h2
      · exact (h h1).elim
      · rw [h2] at hlt;exact mem_erase.mpr ⟨ne_of_lt hlt,muv _⟩
    ·
     intro p₁ hp₁ p₂ hp₂ heq;have q1:=(mf.mp (mf.mp hp₁).1).2;have q0:=(mf.mp (mf.mp hp₂).1).2;have q4:=(mf.mp hp₁).2;have q3:=(mf.mp hp₂).2;split_ifs at heq with h1 h2 h2
     · exact Prod.ext (h1.trans h2.symm) heq
     ·
      rcases q3 with h2' | h2'
      · exact (h2 h2').elim
      · rw [h1] at q1;rw [h2'] at q0;rw [heq] at q1;exact (lt_asymm q1 q0).elim
     ·
      rcases q4 with h1' | h1'
      · exact (h1 h1').elim
      · rw [h1'] at q1;rw [h2] at q0;rw [← heq] at q0;exact (lt_asymm q1 q0).elim
     ·
      rcases q4 with h1' | h1'
      · exact (h1 h1').elim
      ·
       rcases q3 with h2' | h2'
       · exact (h2 h2').elim
       · exact Prod.ext heq (h1'.trans h2'.symm)
    ·
     intro i hi;have hne:=Finset.ne_of_mem_erase hi;rcases lt_or_gt_of_ne hne with hlt | hgt
     ·
      refine ⟨(i,j),mf.mpr ⟨mf.mpr ⟨muv _,hlt⟩,Or.inr rfl⟩,?_⟩;simp [hne]
     ·
      refine ⟨(j,i),mf.mpr ⟨mf.mpr ⟨muv _,hgt⟩,Or.inl rfl⟩,?_⟩;simp
   · simp
  have q9:allp.card=k*(k+1)/2:=B6 k
  cases k with
  | zero=>omega
  | succ k' =>
   have q8:(k'+1)*(k'+1+1)/2=(k'+1)*k'/2+(k'+1):=by
    have q7:(k'+1)*(k'+1+1)=(k'+1)*k'+2*(k'+1):=by ring
    rw [q7,Nat.add_mul_div_left _ _ (by decide:0 < 2)]
   simp only [Nat.add_sub_cancel];omega
 rw [q2,← hcard,← Finset.prod_const];apply Finset.prod_le_prod
 ·
  intro p hp;exact le_of_lt (sub_pos.mpr (hmono (mf.mp (mf.mp hp).1).2))
 ·
  intro p _;have h1:xs 0<=xs p.1:=hmono.monotone (Fin.zero_le _);have h2:xs p.2<=xs (Fin.last k):=hmono.monotone (Fin.le_last _);omega
lemma S4 {k:ℕ} (xs ms:Fin (k+1)->ℤ)
  (hmono:StrictMono xs) :
  ∃ A:ℤ,(A:E)=(T7 xs:E) * T9 (fun i=>(xs i:E)) (fun i=>(ms i:E)):=by
 have q0:∀ j:Fin (k+1),∃ t:ℤ,(t:E)=(T7 xs:E) * ((ms j:E)/∏ i∈Finset.univ.erase j,((xs j:E)-(xs i:E))):=by
  intro j;obtain ⟨s,_,hs⟩:=L9 xs j;refine ⟨s*ms j*T8 xs j,?_⟩
  have hne:(∏ i∈Finset.univ.erase j,((xs j:E)-(xs i:E)))≠0:=by
   apply Finset.prod_ne_zero_iff.mpr;intro i hi;have q1:xs j≠xs i:=fun h=>(Finset.ne_of_mem_erase hi) (hmono.injective h).symm;exact sub_ne_zero.mpr (by exact_mod_cast q1)
  have q2:(T7 xs:E) = (s:E)*(∏ i∈Finset.univ.erase j,((xs j:E)-(xs i:E))) * (T8 xs j:E):=by rw [hs];push_cast;rfl
  rw [q2];field_simp [hne];push_cast;ring
 choose t ht using q0
 refine ⟨∑ j,t j,?_⟩;unfold T9;rw [mul_sum];push_cast;exact sum_congr rfl (fun j _=>ht j)
lemma S1 {k:ℕ} (xs ms:Fin (k+1)->ℤ)
  (hmono:StrictMono xs) :
  ∃ Q:Polynomial ℤ,Polynomial.C (T7 xs:E) * D6 (fun i=>(xs i:E)) (fun i=>(ms i:E)) = Q.map (Int.castRingHom E):=by
 have q0:∀ j:Fin (k+1),∃ Qj:Polynomial ℤ,Polynomial.C (T7 xs:E) * (Polynomial.C ((ms j:E)/∏ i∈Finset.univ.erase j,((xs j:E)-(xs i:E))) * ∏ i∈Finset.univ.erase j,(Polynomial.X-Polynomial.C (xs i:E))) = Qj.map (Int.castRingHom E):=by
  intro j;obtain ⟨s,_,hs⟩:=L9 xs j;refine ⟨Polynomial.C (s*ms j*T8 xs j) * ∏ i∈Finset.univ.erase j,(Polynomial.X-Polynomial.C (xs i)),?_⟩
  have hne:(∏ i∈Finset.univ.erase j,((xs j:E)-(xs i:E)))≠0:=by
   apply Finset.prod_ne_zero_iff.mpr;intro i hi;have q1:xs j≠xs i:=fun h=>(Finset.ne_of_mem_erase hi) (hmono.injective h).symm;exact sub_ne_zero.mpr (by exact_mod_cast q1)
  have q2:(T7 xs:E) * ((ms j:E)/∏ i∈Finset.univ.erase j,((xs j:E)-(xs i:E))) = ((s*ms j*T8 xs j:ℤ):E):=by
   have hc:(T7 xs:E) = (s:E)*(∏ i∈Finset.univ.erase j,((xs j:E)-(xs i:E))) * (T8 xs j:E):=by rw [hs];push_cast;rfl
   rw [hc];field_simp [hne];push_cast;ring
  rw [← mul_assoc,← Polynomial.C_mul,q2];simp [Polynomial.map_mul,Polynomial.map_prod,Polynomial.map_sub]
 choose Qj hQj using q0
 refine ⟨∑ j,Qj j,?_⟩;unfold D6;rw [mul_sum,Polynomial.map_sum];exact sum_congr rfl (fun j _=>hQj j)
lemma P3 (g:E->E) :
  ∀ (m:ℕ) (x:E),iteratedDeriv m (fun t=>g (-t)) x=(-1:E)^m*iteratedDeriv m g (-x):=by
 intro m
 induction m with
 | zero=>intro x;simp [iteratedDeriv_zero]
 | succ m ih =>
  intro x;rw [iteratedDeriv_succ,iteratedDeriv_succ];have q0:iteratedDeriv m (fun t=>g (-t))=fun t=>(-1:E)^m*iteratedDeriv m g (-t):=by ext t;exact ih t
  rw [q0,deriv_const_mul_field];rw [deriv_comp_neg (iteratedDeriv m g) x];ring
lemma Q9 {g:E->E} {a b M₄:E}
  (hcd:∀ t∈Icc a b,ContDiffAt E 4 g t)
  (hM4:∀ t∈Icc a b,|iteratedDeriv 4 g t| <= M₄)
  {x y:E} (hx:x∈Icc a b) (hy:y∈Icc a b) (hxy:x < y) :
  |g y-(g x+(y-x)*deriv g x+(y-x)^2/2*iteratedDeriv 2 g x + (y-x)^3/6*iteratedDeriv 3 g x)| <= M₄*(y-x)^4/24:=by
 have hsub:Icc x y⊆Icc a b:=fun t ht=>⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
 let φ:E->E:=fun t =>
  g y-(g t+(y-t)*deriv g t+(y-t)^2/2*iteratedDeriv 2 g t + (y-t)^3/6*iteratedDeriv 3 g t)
 let C:E:=φ x/(y-x)^4;let ψ:E->E:=fun t=>φ t-C*(y-t)^4
 have hder_ψ:∀ t∈Icc x y,HasDerivAt ψ (-(y-t)^3/6*iteratedDeriv 4 g t+4*C*(y-t)^3) t:=by
  intro t ht;have h4:ContDiffAt E 4 g t:=hcd t (hsub ht);have h3:ContDiffAt E 3 (deriv g) t:=D7 h4
  have h2:ContDiffAt E 2 (iteratedDeriv 2 g) t:=by
   have:=D7 h3
   rwa [show deriv (deriv g)=iteratedDeriv 2 g by rw [← iteratedDeriv_one (f:=g)];exact (iteratedDeriv_succ (n:=1)).symm] at this
  have h1:ContDiffAt E 1 (iteratedDeriv 3 g) t:=by
   have:=D7 h2
   rwa [show deriv (iteratedDeriv 2 g)=iteratedDeriv 3 g from
    (iteratedDeriv_succ (n:=2)).symm] at this
  have hd0:HasDerivAt g (deriv g t) t :=(h4.differentiableAt (by simp)).hasDerivAt
  have hd1:HasDerivAt (deriv g) (iteratedDeriv 2 g t) t:=by
   have:=(h3.differentiableAt (by simp)).hasDerivAt
   rwa [show deriv (deriv g) t=iteratedDeriv 2 g t by rw [← iteratedDeriv_one (f:=g)];exact congrFun (iteratedDeriv_succ (n:=1)).symm t] at this
  have hd2:HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g t) t:=by
   have:=(h2.differentiableAt (by simp)).hasDerivAt
   rwa [show deriv (iteratedDeriv 2 g) t=iteratedDeriv 3 g t from
    congrFun (iteratedDeriv_succ (n:=2)).symm t] at this
  have hd3:HasDerivAt (iteratedDeriv 3 g) (iteratedDeriv 4 g t) t:=by
   have:=(h1.differentiableAt (by simp)).hasDerivAt
   rwa [show deriv (iteratedDeriv 3 g) t=iteratedDeriv 4 g t from
    congrFun (iteratedDeriv_succ (n:=3)).symm t] at this
  have q2:HasDerivAt (fun s=>y-s) (-1) t:=by
   have h:=(hasDerivAt_id t).neg.const_add y;have hfn:(fun x=>y+(-id) x)=(fun s=>y-s):=by ext s;simp [sub_eq_add_neg]
   rwa [hfn] at h
  have hp2:HasDerivAt (fun s=>(y-s)^2/2) (-(y-t)) t:=by
   have h:=(q2.pow 2).div_const 2;have hv:(↑(2:ℕ):E)*(y-t)^(2-1)*(-1)/2=-(y-t):=by push_cast;ring
   rwa [hv] at h
  have hp3:HasDerivAt (fun s=>(y-s)^3/6) (-(y-t)^2/2) t:=by
   have h:=(q2.pow 3).div_const 6;have hv:(↑(3:ℕ):E)*(y-t)^(3-1)*(-1)/6=-(y-t)^2/2:=by push_cast;ring
   rwa [hv] at h
  have hp4:HasDerivAt (fun s=>C*(y-s)^4) (-4*C*(y-t)^3) t:=by
   have h:=(q2.pow 4).const_mul C;have hv:C*((↑(4:ℕ):E)*(y-t)^(4-1)*(-1))=-4*C*(y-t)^3:=by push_cast;ring
   rwa [hv] at h
  have hφ:HasDerivAt φ (-(y-t)^3/6*iteratedDeriv 4 g t) t:=by
   have q6:=((hd0.add (q2.mul hd1)).add (hp2.mul hd2)).add (hp3.mul hd3);have q1:=q6.neg.const_add (g y)
   have hfull':HasDerivAt φ
     (-(deriv g t+(-1*deriv g t+(y-t)*iteratedDeriv 2 g t) + (-(y-t)*iteratedDeriv 2 g t+(y-t)^2/2*iteratedDeriv 3 g t) + (-(y-t)^2/2*iteratedDeriv 3 g t+(y-t)^3/6*iteratedDeriv 4 g t))) t :=
    q1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s=>by simp only [φ,Pi.neg_apply,Pi.add_apply,Pi.mul_apply];ring)
   have hv:-(deriv g t+(-1*deriv g t+(y-t)*iteratedDeriv 2 g t) + (-(y-t)*iteratedDeriv 2 g t+(y-t)^2/2*iteratedDeriv 3 g t) + (-(y-t)^2/2*iteratedDeriv 3 g t+(y-t)^3/6*iteratedDeriv 4 g t)) = -(y-t)^3/6*iteratedDeriv 4 g t:=by ring
   rwa [hv] at hfull'
  have q1:=hφ.sub hp4;have hfull':HasDerivAt ψ (-(y-t)^3/6*iteratedDeriv 4 g t - -4*C*(y-t)^3) t := q1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s=>by simp only [ψ,Pi.sub_apply])
  have hv:-(y-t)^3/6*iteratedDeriv 4 g t - -4*C*(y-t)^3 = -(y-t)^3/6*iteratedDeriv 4 g t+4*C*(y-t)^3:=by ring
  rwa [hv] at hfull'
 have q4:ContinuousOn ψ (Icc x y):=fun t ht=>(hder_ψ t ht).continuousAt.continuousWithinAt
 have hψ_x:ψ x=0:=by
  dsimp [ψ,C];have hne:(y-x)^4≠0:=pow_ne_zero 4 (sub_ne_zero.mpr hxy.ne');rw [div_mul_cancel₀ _ hne,sub_self]
 have hψ_y:ψ y=0:=by simp [ψ,φ]
 obtain ⟨ξ,hξ_ioo,hξ_eq⟩:=exists_deriv_eq_zero hxy q4 (hψ_x.trans hψ_y.symm);have hξ_icc:ξ∈Icc x y:=Ioo_subset_Icc_self hξ_ioo;have q0:deriv ψ ξ=-(y-ξ)^3/6*iteratedDeriv 4 g ξ+4*C*(y-ξ)^3 :=(hder_ψ ξ hξ_icc).deriv;rw [q0] at hξ_eq
 have q3:0 < (y-ξ)^3:=pow_pos (sub_pos.mpr hξ_ioo.2) 3
 have q5:C=iteratedDeriv 4 g ξ/24:=by
  have q7:(y-ξ)^3*(4*C-iteratedDeriv 4 g ξ/6)=0:=by linarith
  have q8:=(mul_eq_zero.mp q7).resolve_left q3.ne';linarith
 have hφ_eq:φ x=iteratedDeriv 4 g ξ*(y-x)^4/24:=by
  have hne:(y-x)^4≠0:=pow_ne_zero 4 (sub_ne_zero.mpr hxy.ne');have h1:φ x=C*(y-x)^4:=by dsimp [C];rw [div_mul_cancel₀ _ hne]
  rw [h1,q5];ring
 change |φ x| <= M₄*(y-x)^4/24;rw [hφ_eq,abs_div,abs_mul,aon (pow_nonneg (sub_pos.mpr hxy).le 4),aop (by norm_num:(0:E) < 24)];have hM:=hM4 ξ (hsub hξ_icc);gcongr
lemma L7 {g:E->E} {a b M₄:E}
  (hcd:∀ t∈Icc a b,ContDiffAt E 4 g t)
  (hM4:∀ t∈Icc a b,|iteratedDeriv 4 g t| <= M₄)
  (_hM4_nonneg:0<=M₄)
  {x y:E} (hx:x∈Icc a b) (hy:y∈Icc a b) :
  |g y-(g x+(y-x)*deriv g x+(y-x)^2/2*iteratedDeriv 2 g x + (y-x)^3/6*iteratedDeriv 3 g x)| <= M₄ * |y-x| ^ 4/24:=by
 rcases lt_trichotomy x y with hlt | rfl | hgt
 ·
  have h:=Q9 hcd hM4 hx hy hlt;rwa [aop (sub_pos.mpr hlt)]
 · simp
 ·
  let g':E->E:=fun t=>g (-t)
  have hcd':∀ t∈Icc (-b) (-a),ContDiffAt E 4 g' t:=by
   intro t ht;have hnt:-t∈Icc a b:=⟨by linarith [ht.2],by linarith [ht.1]⟩;exact (hcd (-t) hnt).comp t contDiffAt_id.neg
  have hM4':∀ t∈Icc (-b) (-a),|iteratedDeriv 4 g' t| <= M₄:=by
   intro t ht;have hnt:-t∈Icc a b:=⟨by linarith [ht.2],by linarith [ht.1]⟩;have heq:=P3 g 4 t;change |iteratedDeriv 4 (fun s=>g (-s)) t| <= M₄;rw [heq];simpa using hM4 (-t) hnt
  have hx':-x∈Icc (-b) (-a):=⟨by linarith [hx.2],by linarith [hx.1]⟩;have hy':-y∈Icc (-b) (-a):=⟨by linarith [hy.2],by linarith [hy.1]⟩;have hlt':-x < -y:=neg_lt_neg hgt;have h:=Q9 hcd' hM4' hx' hy' hlt'
  have hd1:deriv g' (-x)=-deriv g x:=by
   have:=P3 g 1 (-x)
   simpa [g',iteratedDeriv_one] using this
  have hd2:iteratedDeriv 2 g' (-x)=iteratedDeriv 2 g x:=by
   have:=P3 g 2 (-x)
   simpa [g'] using this
  have hd3:iteratedDeriv 3 g' (-x)=-iteratedDeriv 3 g x:=by
   have:=P3 g 3 (-x)
   have q0:(-1:E)^3=-1:=by norm_num
   simp only [neg_neg,q0,neg_one_mul] at this;exact this
  have q2:g' (-x)=g x:=by simp [g']
  have q1:g' (-y)=g y:=by simp [g']
  rw [q1,q2,hd1,hd2,hd3] at h;have q3:|y-x| = -y - -x:=by rw [abs_of_neg (sub_neg.mpr hgt)];ring
  rw [q3];convert h using 2;ring
theorem C2 {g:E->E} {a L M₀ M₄:E}
  (hL:0 < L)
  (hcd:∀ t∈Icc a (a+L),ContDiffAt E 4 g t)
  (hM0:∀ t∈Icc a (a+L),|g t| <= M₀)
  (hM4:∀ t∈Icc a (a+L),|iteratedDeriv 4 g t| <= M₄)
  (hM0_nn:0<=M₀) (hM4_nn:0<=M₄)
  {x:E} (hx:x∈Icc a (a+L)) :
  |deriv g x| <= 100*(M₀/L+L^3*M₄) /\
  |iteratedDeriv 2 g x| <= 1000*(M₀/L^2+L^2*M₄) /\
  |iteratedDeriv 3 g x| <= 10000*(M₀/L^3+L*M₄):=by
 have q2:∃ h:E,|h| = L/6 /\ x+h∈Icc a (a+L)/\x+2*h∈Icc a (a+L)/\x+3*h∈Icc a (a+L):=by
  by_cases hmid:x<=a+L/2
  ·
    refine ⟨L/6,aop (by positivity),?_,?_,?_⟩ <;> exact ⟨by linarith [hx.1],by linarith⟩
  ·
    refine ⟨-(L/6),by rw [abs_neg,aop (by positivity)],?_,?_,?_⟩ <;> exact ⟨by linarith,by linarith [hx.2]⟩
 obtain ⟨h,habs_h,hx1,hx2,hx3⟩:=q2;have q5:h≠0:=by intro he;rw [he,abs_zero] at habs_h;linarith
 let d1:=h*deriv g x;let d2:=h^2*iteratedDeriv 2 g x;let d3:=h^3*iteratedDeriv 3 g x;let Δ1:=g (x+h)-g x;let Δ2:=g (x+2*h)-g x;let Δ3:=g (x+3*h)-g x;let R1:=Δ1-(d1+d2/2+d3/6);let R2:=Δ2-(2*d1+2*d2+4/3*d3);let R3:=Δ3-(3*d1+9/2*d2+9/2*d3)
 have hR1:|R1| <= M₄ * |h| ^ 4/24:=by
  have:=L7 hcd hM4 hM4_nn hx hx1
  have hsub:x+h-x=h:=by ring
  rw [hsub] at this;convert this using 2;dsimp [R1,Δ1,d1,d2,d3];ring
 have hR2:|R2| <= 16*(M₄ * |h| ^ 4)/24:=by
  have:=L7 hcd hM4 hM4_nn hx hx2
  have hsub:x+2*h-x=2*h:=by ring
  rw [hsub,abs_mul,aop (by norm_num:(0:E) < 2)] at this;have q4:(2 * |h|)^4=16 * |h| ^ 4:=by ring
  rw [q4] at this
  calc
   |R2| <= M₄*(16 * |h| ^ 4)/24:=by convert this using 2;dsimp [R2,Δ2,d1,d2,d3];ring
   _ = 16*(M₄ * |h| ^ 4)/24:=by ring
 have hR3:|R3| <= 81*(M₄ * |h| ^ 4)/24:=by
  have:=L7 hcd hM4 hM4_nn hx hx3
  have hsub:x+3*h-x=3*h:=by ring
  rw [hsub,abs_mul,aop (by norm_num:(0:E) < 3)] at this;have q3:(3 * |h|)^4=81 * |h| ^ 4:=by ring
  rw [q3] at this
  calc
   |R3| <= M₄*(81 * |h| ^ 4)/24:=by convert this using 2;dsimp [R3,Δ3,d1,d2,d3];ring
   _ = 81*(M₄ * |h| ^ 4)/24:=by ring
 have hΔ1:|Δ1| <= 2*M₀:=by dsimp [Δ1];linarith [abs_sub (g (x+h)) (g x),hM0 (x+h) hx1,hM0 x hx]
 have hΔ2:|Δ2| <= 2*M₀:=by dsimp [Δ2];linarith [abs_sub (g (x+2*h)) (g x),hM0 (x+2*h) hx2,hM0 x hx]
 have hΔ3:|Δ3| <= 2*M₀:=by dsimp [Δ3];linarith [abs_sub (g (x+3*h)) (g x),hM0 (x+3*h) hx3,hM0 x hx]
 have q9:d1=3*Δ1-3/2*Δ2+1/3*Δ3-(3*R1-3/2*R2+1/3*R3):=by dsimp [R1,R2,R3];ring
 have q8:d2=-5*Δ1+4*Δ2-Δ3-(-5*R1+4*R2-R3):=by dsimp [R1,R2,R3];ring
 have q7:d3=3*Δ1-3*Δ2+Δ3-(3*R1-3*R2+R3):=by dsimp [R1,R2,R3];ring
 have q6:0<=M₄ * |h| ^ 4:=mul_nonneg hM4_nn (pow_nonneg (abs_nonneg h) 4)
 have w2:|d1| <= 10*M₀+3*(M₄ * |h| ^ 4):=by
  rw [q9]
  have q1:|3*Δ1-3/2*Δ2+1/3*Δ3-(3*R1-3/2*R2+1/3*R3)| <= 3 * |Δ1| + 3/2 * |Δ2| + 1/3 * |Δ3| + 3 * |R1| + 3/2 * |R2| + 1/3 * |R3|:=by
   have e1:=abs_sub (3*Δ1-3/2*Δ2+1/3*Δ3) (3*R1-3/2*R2+1/3*R3);have e2:=abs_add_le (3*Δ1-3/2*Δ2) (1/3*Δ3);have e3:=abs_sub (3*Δ1) (3/2*Δ2);have e4:=abs_add_le (3*R1-3/2*R2) (1/3*R3);have e5:=abs_sub (3*R1) (3/2*R2)
   simp only [abs_mul,aop (by norm_num:(0:E) < 3),aop (by norm_num:(0:E) < 3/2),aop (by norm_num:(0:E) < 1/3)] at e2 e3 e4 e5;linarith
  linarith
 have w1:|d2| <= 20*M₀+7*(M₄ * |h| ^ 4):=by
  rw [q8]
  have q1:|-5*Δ1+4*Δ2-Δ3-(-5*R1+4*R2-R3)| <= 5 * |Δ1| + 4 * |Δ2| + |Δ3| + 5 * |R1| + 4 * |R2| + |R3|:=by
   have e1:=abs_sub (-5*Δ1+4*Δ2-Δ3) (-5*R1+4*R2-R3);have e2:=abs_sub (-5*Δ1+4*Δ2) Δ3;have e3:=abs_add_le (-5*Δ1) (4*Δ2);have e4:=abs_sub (-5*R1+4*R2) R3;have e5:=abs_add_le (-5*R1) (4*R2)
   simp only [abs_mul,abs_neg,aop (by norm_num:(0:E) < 5),aop (by norm_num:(0:E) < 4)] at e3 e5;linarith
  linarith
 have w0:|d3| <= 14*M₀+6*(M₄ * |h| ^ 4):=by
  rw [q7]
  have q1:|3*Δ1-3*Δ2+Δ3-(3*R1-3*R2+R3)| <= 3 * |Δ1| + 3 * |Δ2| + |Δ3| + 3 * |R1| + 3 * |R2| + |R3|:=by
   have e1:=abs_sub (3*Δ1-3*Δ2+Δ3) (3*R1-3*R2+R3);have e2:=abs_add_le (3*Δ1-3*Δ2) Δ3;have e3:=abs_sub (3*Δ1) (3*Δ2);have e4:=abs_add_le (3*R1-3*R2) R3;have e5:=abs_sub (3*R1) (3*R2);simp only [abs_mul,aop (by norm_num:(0:E) < 3)] at e3 e5;linarith
  linarith
 have q0:0 < |h|:=abs_pos.mpr q5;refine ⟨?_,?_,?_⟩
 ·
  have h1:|h| * |deriv g x| <= 10*M₀+3*(M₄ * |h| ^ 4):=by simpa [d1,abs_mul] using w2
  rw [← le_div_iff₀' q0] at h1
  calc
   |deriv g x| <= (10*M₀+3*(M₄ * |h| ^ 4)) / |h|:=h1
   _ = 10*(M₀ / |h|)+3*M₄ * |h| ^ 3:=by field_simp
   _ = 60*(M₀/L)+3/216*(L^3*M₄):=by rw [habs_h];ring
   _ <= 100*(M₀/L+L^3*M₄):=by
    have:0<=M₀/L:=div_nonneg hM0_nn hL.le
    have:0<=L^3*M₄:=by positivity
    linarith
 ·
  have h2:|h| ^ 2 * |iteratedDeriv 2 g x| <= 20*M₀+7*(M₄ * |h| ^ 4):=by simpa [d2,abs_mul,abs_pow] using w1
  rw [← le_div_iff₀' (pow_pos q0 2)] at h2
  calc
   |iteratedDeriv 2 g x| <= (20*M₀+7*(M₄ * |h| ^ 4)) / |h| ^ 2:=h2
   _ = 20*(M₀ / |h| ^ 2)+7*M₄ * |h| ^ 2:=by field_simp
   _ = 720*(M₀/L^2)+7/36*(L^2*M₄):=by rw [habs_h];ring
   _ <= 1000*(M₀/L^2+L^2*M₄):=by
    have:0<=M₀/L^2:=div_nonneg hM0_nn (sq_nonneg L)
    have:0<=L^2*M₄:=by positivity
    linarith
 ·
  have h3:|h| ^ 3 * |iteratedDeriv 3 g x| <= 14*M₀+6*(M₄ * |h| ^ 4):=by simpa [d3,abs_mul,abs_pow] using w0
  rw [← le_div_iff₀' (pow_pos q0 3)] at h3
  calc
   |iteratedDeriv 3 g x| <= (14*M₀+6*(M₄ * |h| ^ 4)) / |h| ^ 3:=h3
   _ = 14*(M₀ / |h| ^ 3)+6*M₄ * |h|:=by field_simp
   _ = 3024*(M₀/L^3)+L*M₄:=by rw [habs_h];ring
   _ <= 10000*(M₀/L^3+L*M₄):=by
    have:0<=M₀/L^3:=div_nonneg hM0_nn (pow_nonneg hL.le 3)
    have:0<=L*M₄:=by positivity
    linarith
lemma P6 (c:E) (n:ℕ) {u:E} (hu:u≠0) :
  HasDerivAt (fun t:E=>c/t^n) (-(n:E)*c/u^(n+1)) u:=by
 have h1:HasDerivAt (fun t:E=>t^n) ((n:E)*u^(n-1)) u:=hasDerivAt_pow n u
 have h2:HasDerivAt (fun t:E=>c/t^n)
   ((0*u^n-c*((n:E)*u^(n-1)))/(u^n)^2) u :=
  (hasDerivAt_const u c).div h1 (pow_ne_zero n hu)
 convert h2 using 1
 cases n with
 | zero=>simp
 | succ k =>
  simp only [Nat.add_sub_cancel];have q1:u^(k+1)≠0:=pow_ne_zero _ hu;have q0:(u^(k+1))^2≠0:=pow_ne_zero _ q1;field_simp [hu,q1,q0];ring
lemma K1 (c:E) (n:ℕ) (m:ℕ) {u:E} (hu:u≠0) :
  ContDiffAt E m (fun t:E=>c/t^n) u :=
 contDiffAt_const.div (contDiffAt_id.pow n) (pow_ne_zero n hu)
lemma H1 (c:E) {u:E} (hu:0 < u) :
  deriv (fun t:E=>c/t^2) u=-2*c/u^3:=by
 simpa using (P6 c 2 hu.ne').deriv
lemma H0 (c:E) {u:E} (hu:0 < u) :
  iteratedDeriv 2 (fun t:E=>c/t^2) u=6*c/u^4:=by
 rw [iteratedDeriv_succ,iteratedDeriv_one]
 have heq:(fun t=>deriv (fun s:E=>c/s^2) t) =ᶠ[𝓝 u] (fun t=>(-2*c)/t^3):=by
  filter_upwards [Ioi_mem_nhds hu] with t ht
  exact H1 c ht
 rw [Filter.EventuallyEq.deriv_eq heq];have hd:=(P6 (-2*c) 3 hu.ne').deriv;convert hd using 1;ring
lemma G1 (c:E) {u:E} (hu:0 < u) :
  iteratedDeriv 3 (fun t:E=>c/t^2) u=-24*c/u^5:=by
 rw [iteratedDeriv_succ]
 have heq:(fun t=>iteratedDeriv 2 (fun s:E=>c/s^2) t) =ᶠ[𝓝 u]
   (fun t=>(6*c)/t^4):=by
  filter_upwards [Ioi_mem_nhds hu] with t ht
  exact H0 c ht
 rw [Filter.EventuallyEq.deriv_eq heq];have hd:=(P6 (6*c) 4 hu.ne').deriv;convert hd using 1;ring
lemma G0 (c:E) {u:E} (hu:0 < u) :
  iteratedDeriv 4 (fun t:E=>c/t^2) u=120*c/u^6:=by
 rw [iteratedDeriv_succ]
 have heq:(fun t=>iteratedDeriv 3 (fun s:E=>c/s^2) t) =ᶠ[𝓝 u]
   (fun t=>(-24*c)/t^5):=by
  filter_upwards [Ioi_mem_nhds hu] with t ht
  exact G1 c ht
 rw [Filter.EventuallyEq.deriv_eq heq];have hd:=(P6 (-24*c) 5 hu.ne').deriv;convert hd using 1;ring
section
open Classical
noncomputable def D9 (f:E->E) (M:ℕ) (δ:E):Finset ℤ := (Finset.Icc (M:ℤ) (2*(M:ℤ))).filter
  (fun n=>|f (n:E)-(round (f (n:E)):E)| < δ)
lemma K4 {x:E} {m:ℤ} (h:|x-(m:E)| < 1/2) :
  round x=m:=by
 have h1:=abs_sub_round x
 have q0:|(round x:E)-(m:E)| < 1:=by
  calc
   |(round x:E)-(m:E)| = |(round x:E)-x+(x-(m:E))|:=by ring_nf
   _ <= |(round x:E)-x| + |x-(m:E)|:=abs_add_le _ _
   _ = |x-(round x:E)| + |x-(m:E)|:=by rw [abs_sub_comm]
   _ < 1/2+1/2:=by linarith
   _ = 1:=by norm_num
 have q1:|(round x-m:ℤ)| < 1:=by exact_mod_cast q0
 have:=abs_lt.mp q1
 omega
def Q0 (P:Polynomial E):Prop :=∃ q:ℕ,0 < q/\∃ Q:Polynomial ℤ,Polynomial.C (q:E)*P=Q.map (Int.castRingHom E)
noncomputable def D5 (P:Polynomial E):ℕ:=by
 classical
 exact if h:Q0 P then Nat.find h else 0
lemma B5 {P:Polynomial E} (h:Q0 P):0 < D5 P:=by
 classical
 rw [D5,dif_pos h];exact (Nat.find_spec h).1
lemma C5 {P:Polynomial E} (h:Q0 P) :
  ∃ Q:Polynomial ℤ,Polynomial.C (D5 P:E)*P=Q.map (Int.castRingHom E):=by
 classical
 rw [D5,dif_pos h];exact (Nat.find_spec h).2
lemma C6 {P:Polynomial E} {q:ℕ} (hq:0 < q)
  (hQ:∃ Q:Polynomial ℤ,Polynomial.C (q:E)*P=Q.map (Int.castRingHom E)) :
  D5 P<=q:=by
 classical
 have h:Q0 P:=⟨q,hq,hQ⟩;rw [D5,dif_pos h];exact Nat.find_min' h ⟨hq,hQ⟩
lemma S7 {P:Polynomial E} (h:Q0 P)
  (n m:ℤ) (hne:P.eval (n:E)≠(m:E)) :
  1/(D5 P:E) <= |P.eval (n:E)-(m:E)|:=by
 obtain ⟨Q,hQ⟩:=C5 h;have q1:(0:E) < (D5 P:E):=by exact_mod_cast B5 h
 have heval:(D5 P:E)*P.eval (n:E)=((Q.eval n:ℤ):E):=by
  have h1:=congrArg (Polynomial.eval (Int.castRingHom E n)) hQ;rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_map_apply] at h1;simpa using h1
 have q0:(D5 P:E)*(P.eval (n:E)-(m:E)) = ((Q.eval n-(D5 P:ℤ)*m:ℤ):E):=by push_cast;linarith
 have q3:Q.eval n-(D5 P:ℤ)*m≠0:=by
  intro h0;apply hne;have q4:(D5 P:E)*(P.eval (n:E)-(m:E))=0:=by rw [q0,h0,Int.cast_zero]
  have hsub:=(mul_eq_zero.mp q4).resolve_left q1.ne';linarith
 have q2:(1:E) <= |(D5 P:E)*(P.eval (n:E)-(m:E))|:=by
  rw [q0]
  have:(1:ℤ) <= |Q.eval n-(D5 P:ℤ)*m|:=Int.one_le_abs q3
  exact_mod_cast this
 rw [abs_mul,aop q1] at q2;rw [div_le_iff₀ q1];linarith
lemma L5 {P:Polynomial E} (hdeg:P.natDegree<=3)
  (xs ms:Fin 4->ℤ) (hmono:StrictMono xs)
  (heval:∀ i,P.eval (xs i:E)=(ms i:E)) :
  Q0 P/\(D5 P:E)<=((xs 3-xs 0:ℤ):E)^6:=by
 have q4:Function.Injective (fun i=>(xs i:E)):=by
  intro i j h;exact hmono.injective (Int.cast_injective h)
 have hP:P=D6 (fun i=>(xs i:E)) (fun i=>(ms i:E)) :=Q2 _ _ q4 P hdeg heval;obtain ⟨Q,hQ⟩:=S1 xs ms hmono;have q1:0 < T7 xs:=K5 xs hmono
 let q:ℕ:=(T7 xs).toNat;have q3:(q:ℤ)=T7 xs:=Int.toNat_of_nonneg q1.le;have q0:0 < q:=by omega
 have hqR:(q:E)=(T7 xs:E):=by exact_mod_cast q3
 have hQ':Polynomial.C (q:E)*P=Q.map (Int.castRingHom E):=by rw [hqR,hP];exact hQ
 have q5:Q0 P:=⟨q,q0,Q,hQ'⟩;have hle:D5 P<=q:=C6 q0 ⟨Q,hQ'⟩;have q2:T7 xs<=(xs 3-xs 0)^6:=by simpa using G4 xs hmono
 refine ⟨q5,?_⟩;have h1:(D5 P:E)<=(q:E):=by exact_mod_cast hle
 have h2:(q:E)<=((xs 3-xs 0:ℤ):E)^6:=by rw [hqR];exact_mod_cast q2
 exact h1.trans h2
lemma C3 {f:E->E} {M:ℕ} {δ lam c:E}
  (hδ:0 < δ) (hlam:0 < lam) (hc:1<=c)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder:∀ t∈Icc (M:E) (2*(M:E)),|iteratedDeriv 4 f t| <= c*lam)
  (xs:Fin 5->ℤ) (hmono:StrictMono xs)
  (hmem:∀ i,xs i∈D9 f M δ)
  (hnotcubic:T9 (fun i=>(xs i:E)) (fun i=>(round (f (xs i:E)):E))≠0) :
  min ((c*lam)^(-(1/10:E))) (δ^(-(1/6:E))/2)<=((xs 4-xs 0:ℤ):E):=by
 let ms:Fin 5->ℤ:=fun i=>round (f (xs i:E));let D:ℤ:=T7 xs;have w1:0 < D:=K5 xs hmono;have q2:(0:E) < (D:E):=by exact_mod_cast w1
 obtain ⟨A,hA⟩:=S4 xs ms hmono
 have w7:A≠0:=by
  intro h0;rw [h0,Int.cast_zero] at hA;exact hnotcubic ((mul_eq_zero.mp hA.symm).resolve_left q2.ne')
 have w9:(1:E) <= |(A:E)|:=by
  have:(1:ℤ) <= |A|:=Int.one_le_abs w7
  exact_mod_cast this
 have q9:StrictMono (fun i=>(xs i:E)):=fun i j h=>Int.cast_lt.mpr (hmono h)
 have q5:Icc (xs 0:E) (xs 4:E)⊆Icc (M:E) (2*(M:E)):=by
  intro t ht;have h0:=mfc.mp (mf.mp (hmem 0)).1;have h4:=mfc.mp (mf.mp (hmem 4)).1;exact ⟨ltr (by exact_mod_cast h0.1) ht.1,ltr ht.2 (by exact_mod_cast h4.2)⟩
 have w0:ContDiffOn E 4 f (Icc (xs 0:E) (xs 4:E)) := fun t ht=>(hcd t (q5 ht)).contDiffWithinAt;obtain ⟨ξ,hξ_ioo,hξ_eq⟩ :=L0 (by decide:1<=4) (fun i=>(xs i:E)) f q9 w0
 have hξ_M:ξ∈Icc (M:E) (2*(M:E)):=q5 (Ioo_subset_Icc_self hξ_ioo);let err:Fin 5->E:=fun i=>f (xs i:E)-(ms i:E);have q7:∀ i,|err i| < δ:=fun i=>(mf.mp (hmem i)).2
 have q3:T9 (fun i=>(xs i:E)) (fun i=>(ms i:E)) = T9 (fun i=>(xs i:E)) (f ∘ (fun i=>(xs i:E))) -
   T9 (fun i=>(xs i:E)) err:=by
  unfold T9;rw [← Finset.sum_sub_distrib];apply sum_congr rfl;intro j _;dsimp [err];ring
 have v1:24*(A:E)=(D:E)*iteratedDeriv 4 f ξ -
   24*((D:E)*T9 (fun i=>(xs i:E)) err):=by
  rw [hA,q3,hξ_eq];have w8:((4:ℕ).factorial:E)=24:=by norm_num [Nat.factorial]
  rw [w8];ring
 let L:E:=((xs 4-xs 0:ℤ):E)
 have q1:0 < L:=by
  have:xs 0 < xs 4:=hmono (by decide:(0:Fin 5) < 4)
  dsimp [L];exact_mod_cast sub_pos.mpr this
 have w6:(D:E)<=L^10:=by
  have:=G4 xs hmono
  dsimp [D,L];exact_mod_cast this
 have w3:|(D:E)*T9 (fun i=>(xs i:E)) err| <= 5*δ*L^6:=by
  unfold T9;rw [mul_sum]
  calc
   |∑ j:Fin 5,(D:E)*(err j/∏ i∈Finset.univ.erase j,((xs j:E)-(xs i:E)))|
     <= ∑ j:Fin 5,|(D:E)*(err j/∏ i∈Finset.univ.erase j,((xs j:E)-(xs i:E)))| :=
    Finset.abs_sum_le_sum_abs _ _
   _ <= ∑ _j:Fin 5,(δ*L^6):=by
    apply sls;intro j _;obtain ⟨s,hs_or,hs_eq⟩:=L9 xs j
    have hne:(∏ i∈Finset.univ.erase j,((xs j:E)-(xs i:E)))≠0:=by
     apply Finset.prod_ne_zero_iff.mpr;intro i hi
     have:xs j≠xs i:=fun h=>(Finset.ne_of_mem_erase hi) (hmono.injective h).symm
     exact sub_ne_zero.mpr (by exact_mod_cast this)
    have w5:(D:E)=(s:E)*(∏ i∈Finset.univ.erase j,((xs j:E)-(xs i:E))) * (T8 xs j:E):=by dsimp [D];rw [hs_eq];push_cast;rfl
    have q4:(D:E)*(err j/∏ i∈Finset.univ.erase j,((xs j:E)-(xs i:E))) = (s:E)*err j*(T8 xs j:E):=by rw [w5];field_simp [hne]
    rw [q4,abs_mul,abs_mul];have hs1:|(s:E)| = 1:=by rcases hs_or with rfl | rfl <;> norm_num
    have q6:(0:E)<=(T8 xs j:E):=by exact_mod_cast (H7 xs hmono j).le
    have w4:(T8 xs j:E)<=L^6:=by
     have:=M7 xs hmono j
     dsimp [L];exact_mod_cast this
    rw [hs1,one_mul,aon q6];exact mul_le_mul (q7 j).le w4 q6 hδ.le
   _ = 5*δ*L^6:=by simp;ring
 have v0:(24:E)<=c*lam*L^10+120*δ*L^6:=by
  have h1:(24:E) <= |24*(A:E)|:=by rw [abs_mul,aop (by norm_num:(0:E) < 24)];linarith
  have h2:|24*(A:E)| <= |(D:E)*iteratedDeriv 4 f ξ| + 24 * |(D:E)*T9 (fun i=>(xs i:E)) err|:=by
   rw [v1]
   have:=abs_sub ((D:E)*iteratedDeriv 4 f ξ)
    (24*((D:E)*T9 (fun i=>(xs i:E)) err))
   rw [abs_mul (24:E),aop (by norm_num:(0:E) < 24)] at this;exact this
  have h3:|(D:E)*iteratedDeriv 4 f ξ| <= c*lam*L^10:=by
   rw [abs_mul,aop q2]
   calc
    (D:E) * |iteratedDeriv 4 f ξ| <= L^10*(c*lam) :=mul_le_mul w6 (hder ξ hξ_M) (abs_nonneg _) (pow_nonneg q1.le 10)
    _ = c*lam*L^10:=by ring
  linarith
 have q0:0 < c*lam:=by positivity
 by_cases hcase:(12:E)<=c*lam*L^10
 ·
  apply ltr (min_le_left _ _);have q8:(c*lam)⁻¹<=L^10:=by rw [inv_le_iff_one_le_mul₀' q0];linarith
  have hrp:=rpl (by positivity) q8 (by norm_num:(0:E)<=1/10);rw [Real.inv_rpow q0.le,← rpow_neg q0.le] at hrp;rw [← rpn L 10,← rpm q1.le] at hrp;norm_num at hrp;exact hrp
 ·
  push Not at hcase
  apply ltr (min_le_right _ _);have h12:(12:E)<=120*δ*L^6:=by linarith
  have q8:(64*δ)⁻¹<=L^6:=by rw [inv_le_iff_one_le_mul₀' (by positivity)];linarith
  have hrp:=rpl (by positivity) q8 (by norm_num:(0:E)<=1/6)
  have h64:((64*δ)⁻¹)^(1/6:E)=δ^(-(1/6:E))/2:=by
   rw [Real.inv_rpow (by positivity),mul_rpow (by norm_num) hδ.le,mul_inv,← rpow_neg hδ.le]
   have h26:(64:E)^(1/6:E)=2:=by
    have w2:(64:E)=(2:E)^(6:E):=by norm_num
    rw [w2,← rpm (by norm_num:(0:E)<=2)];norm_num
   rw [h26];ring
  rw [h64,← rpn L 6,← rpm q1.le] at hrp;norm_num at hrp;exact hrp
lemma K9 {f:E->E} {M:ℕ} {δ lam:E}
  (hlam:0 < lam)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder_lo:∀ t∈Icc (M:E) (2*(M:E)),lam <= |iteratedDeriv 4 f t|)
  {P:Polynomial E} (hdeg:P.natDegree<=3)
  {r:ℕ} (b:Fin r->ℤ) (hb_mono:StrictMono b)
  (hb_mem:∀ i,b i∈D9 f M δ)
  (hb_P:∀ i,P.eval (b i:E)=(round (f (b i:E)):E)) :
  ((Finset.univ:Finset (Fin (r-1))).filter (fun (i:Fin (r-1)) =>
   ∃ x∈Ioo (b ⟨i.1,by omega⟩:E) (b ⟨i.1+1,by omega⟩:E),δ < |f x-P.eval x|)).card<=3:=by
 classical
 let B:=(Finset.univ:Finset (Fin (r-1))).filter (fun (i:Fin (r-1)) =>
  ∃ x∈Ioo (b ⟨i.1,by omega⟩:E) (b ⟨i.1+1,by omega⟩:E),δ < |f x-P.eval x|)
 change B.card<=3
 by_contra hgt
 have v0:4<=B.card:=by omega
 let emb:=B.orderEmbOfFin rfl;let idx:Fin 4->Fin (r-1):=fun m=>emb ⟨m.1,ltl m.2 v0⟩;have q3:StrictMono idx:=fun i j hij=>emb.strictMono (by exact hij);have q6:∀ m:Fin 4,idx m∈B:=fun m=>oem B rfl _
 let g:E->E:=fun x=>f x-P.eval x
 have w3:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 g t:=fun t ht =>
  (hcd t ht).sub (P4 P 4).contDiffAt
 have q8:∀ m:Fin 4,∃ y∈Ioo (b ⟨(idx m).1,by omega⟩:E) (b ⟨(idx m).1+1,by omega⟩:E),deriv g y=0:=by
  intro m;let i0:Fin r:=⟨(idx m).1,by omega⟩;let i1:Fin r:=⟨(idx m).1+1,by omega⟩;have hlt:(b i0:E) < (b i1:E):=by exact_mod_cast hb_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (idx m).1))
  have hsub:Icc (b i0:E) (b i1:E)⊆Icc (M:E) (2*(M:E)):=by
   intro t ht;have h0:=mfc.mp (mf.mp (hb_mem i0)).1;have h1:=mfc.mp (mf.mp (hb_mem i1)).1;exact ⟨ltr (by exact_mod_cast h0.1) ht.1,ltr ht.2 (by exact_mod_cast h1.2)⟩
  have w2:ContinuousOn g (Icc (b i0:E) (b i1:E)) := fun t ht=>(w3 t (hsub ht)).continuousAt.continuousWithinAt;have hg0:|g (b i0:E)| < δ:=by dsimp [g];rw [hb_P i0];exact (mf.mp (hb_mem i0)).2
  have hg1:|g (b i1:E)| < δ:=by dsimp [g];rw [hb_P i1];exact (mf.mp (hb_mem i1)).2
  obtain ⟨x0,hx0_ioo,hx0_gt⟩:=(mf.mp (q6 m)).2;rcases lt_or_ge (g x0) 0 with hneg | hnn
  ·
   obtain ⟨y,hy_icc,hy_min⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlt.le) w2
   have w0:g y < -δ:=by
    have hle:g y<=g x0:=hy_min (Ioo_subset_Icc_self hx0_ioo);have hgx:-g x0 > δ:=by rwa [abs_of_neg hneg] at hx0_gt
    linarith
   have q2:y≠(b i0:E):=by intro he;rw [he] at w0;linarith [(abs_lt.mp hg0).1]
   have q1:y≠(b i1:E):=by intro he;rw [he] at w0;linarith [(abs_lt.mp hg1).1]
   have q0:y∈Ioo (b i0:E) (b i1:E) :=⟨lt_of_le_of_ne hy_icc.1 q2.symm,lt_of_le_of_ne hy_icc.2 q1⟩;have w5:IsLocalMin g y:=hy_min.isLocalMin (Icc_mem_nhds q0.1 q0.2);exact ⟨y,q0,w5.deriv_eq_zero⟩
  ·
   obtain ⟨y,hy_icc,hy_max⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt.le) w2
   have w1:δ < g y:=by
    have hle:g x0<=g y:=hy_max (Ioo_subset_Icc_self hx0_ioo);have hgx:g x0 > δ:=by rwa [aon hnn] at hx0_gt
    linarith
   have q2:y≠(b i0:E):=by intro he;rw [he] at w1;linarith [(abs_lt.mp hg0).2]
   have q1:y≠(b i1:E):=by intro he;rw [he] at w1;linarith [(abs_lt.mp hg1).2]
   have q0:y∈Ioo (b i0:E) (b i1:E) :=⟨lt_of_le_of_ne hy_icc.1 q2.symm,lt_of_le_of_ne hy_icc.2 q1⟩;have w5:IsLocalMax g y:=hy_max.isLocalMax (Icc_mem_nhds q0.1 q0.2);exact ⟨y,q0,w5.deriv_eq_zero⟩
 choose ys hys_ioo hys_eq using q8
 have q4:StrictMono ys:=by
  intro m1 m2 hlt;have w7:(idx m1).1 < (idx m2).1:=q3 hlt;have h1:ys m1 < (b ⟨(idx m1).1+1,by omega⟩:E):=(hys_ioo m1).2;have h2:(b ⟨(idx m2).1,by omega⟩:E) < ys m2:=(hys_ioo m2).1
  have hle:(b ⟨(idx m1).1+1,by omega⟩:E)<=(b ⟨(idx m2).1,by omega⟩:E):=by
   have hf:(⟨(idx m1).1+1,by omega⟩:Fin r)<=⟨(idx m2).1,by omega⟩:=by show (idx m1).1+1<=(idx m2).1;omega
   exact_mod_cast hb_mono.monotone hf
  linarith
 have q5:Icc (ys 0) (ys 3)⊆Icc (M:E) (2*(M:E)):=by
  intro t ht;have w8:(M:E)<=(b ⟨(idx 0).1,by omega⟩:E):=by exact_mod_cast (mfc.mp (mf.mp (hb_mem _)).1).1
  have w9:(b ⟨(idx 3).1+1,by omega⟩:E)<=2*(M:E):=by exact_mod_cast (mfc.mp (mf.mp (hb_mem _)).1).2
  exact ⟨ltr (w8.trans (hys_ioo 0).1.le) ht.1,ltr ht.2 ((hys_ioo 3).2.le.trans w9)⟩
 have w6:ContDiffOn E 3 (deriv g) (Icc (ys 0) (ys 3)):=by
  intro t ht;have h4:ContDiffAt E 4 g t:=w3 t (q5 ht);exact (D7 h4).contDiffWithinAt
 obtain ⟨ξ,hξ_mem,_,hξ_eq⟩ :=L8 3 ys (deriv g) q4 w6 hys_eq;have hξ_M:ξ∈Icc (M:E) (2*(M:E)):=q5 hξ_mem;have q9:iteratedDeriv 4 g ξ=0:=by rw [iteratedDeriv_succ'];exact hξ_eq
 have w4:=L4 (hcd ξ hξ_M) (P4 P 4).contDiffAt
 have hP4:iteratedDeriv 4 (fun t=>P.eval t) ξ=0:=by
  rw [L1 P 4 (by omega) ξ];have hc4:P.coeff 4=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega);rw [hc4,mul_zero]
 have q7:iteratedDeriv 4 f ξ=0:=by
  change iteratedDeriv 4 (fun t=>f t-P.eval t) ξ=0 at q9;rw [w4,hP4,sub_zero] at q9;exact q9
 have hlo:=hder_lo ξ hξ_M;rw [q7,abs_zero] at hlo;linarith
structure T5 (f:E->E) (M:ℕ) (δ:E) where
 pts:Finset ℤ
 poly:Polynomial E
 hsub:pts⊆D9 f M δ
 hdeg:poly.natDegree<=3
 hcard:5<=pts.card
 heval:∀ n∈pts,poly.eval (n:E)=(round (f (n:E)):E)
 hclose:∀ x∈Icc ((pts.min' (card_pos.mp (by omega)):ℤ):E)
   ((pts.max' (card_pos.mp (by omega)):ℤ):E),
  |f x-poly.eval x| <= δ
lemma T5.nonempty {f M δ} (A:T5 f M δ):A.pts.Nonempty :=card_pos.mp (by have:=A.hcard;omega)
noncomputable def T5.lo {f M δ} (A:T5 f M δ):ℤ :=A.pts.min' A.nonempty
noncomputable def T5.hi {f M δ} (A:T5 f M δ):ℤ :=A.pts.max' A.nonempty
noncomputable def T5.len {f M δ} (A:T5 f M δ):E :=((A.hi-A.lo:ℤ):E)
lemma T5.len_ge_four {f M δ} (A:T5 f M δ):(4:E)<=A.len:=by
 have hsub:A.pts⊆Finset.Icc A.lo A.hi:=fun n hn =>
  mfc.mpr ⟨min'_le _ _ hn,le_max' _ _ hn⟩
 have hc:=clc hsub;rw [Int.card_Icc] at hc;have h5:=A.hcard;dsimp [T5.len]
 have:(4:ℤ)<=A.hi-A.lo:=by omega
 exact_mod_cast this
lemma T5.hasIntDenom {f M δ} (A:T5 f M δ):Q0 A.poly:=by
 let emb:=A.pts.orderEmbOfFin rfl;let xs:Fin 4->ℤ:=fun i=>emb ⟨i.1,ltl i.2 (by have:=A.hcard;omega)⟩;have q0:StrictMono xs:=fun i j h=>emb.strictMono h;let ms:Fin 4->ℤ:=fun i=>round (f (xs i:E))
 have hev:∀ i,A.poly.eval (xs i:E)=(ms i:E):=fun i =>
  A.heval (xs i) (oem A.pts rfl _)
 exact (L5 A.hdeg xs ms q0 hev).1
noncomputable def T5.denom {f M δ} (A:T5 f M δ):ℕ :=D5 A.poly
lemma T5.denom_pos {f M δ} (A:T5 f M δ):0 < A.denom :=B5 A.hasIntDenom
lemma T5.len_le {f:E->E} {M:ℕ} {δ lam:E}
  (hδ:0 < δ) (hlam:0 < lam)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder_lo:∀ t∈Icc (M:E) (2*(M:E)),lam <= |iteratedDeriv 4 f t|)
  (A:T5 f M δ) :
  A.len<=8*(δ/lam)^(1/4:E):=by
 have q0:0 < A.len:=ltl (by norm_num) A.len_ge_four;let α:Fin 5->E:=fun j=>(A.lo:E)+(j:E)*(A.len/4)
 have hα_mono:StrictMono α:=by
  intro i j hij;dsimp [α];have w2:(i:E) < (j:E):=by exact_mod_cast hij
  nlinarith
 have hα_0:α 0=(A.lo:E):=by simp [α]
 have hα_4:α 4=(A.hi:E):=by dsimp [α,T5.len];push_cast;ring
 have hα_mem:∀ j:Fin 5,α j∈Icc (A.lo:E) (A.hi:E):=by
  intro j;rw [← hα_0,← hα_4];exact ⟨hα_mono.monotone (Fin.zero_le j),hα_mono.monotone (Fin.le_last j)⟩
 have q1:Icc (α 0) (α 4)⊆Icc (M:E) (2*(M:E)):=by
  rw [hα_0,hα_4];intro t ht;have q7:=mfc.mp (mf.mp (A.hsub (Finset.min'_mem A.pts A.nonempty))).1;have q8:=mfc.mp (mf.mp (A.hsub (Finset.max'_mem A.pts A.nonempty))).1
  exact ⟨ltr (by exact_mod_cast q7.1) ht.1,ltr ht.2 (by exact_mod_cast q8.2)⟩
 let g:E->E:=fun t=>f t-A.poly.eval t
 have w0:ContDiffOn E 4 g (Icc (α 0) (α 4)):=fun t ht =>
  ((hcd t (q1 ht)).sub (P4 A.poly 4).contDiffAt).contDiffWithinAt
 obtain ⟨ξ,hξ_ioo,hξ_eq⟩ :=L0 (by decide:1<=4) α g hα_mono w0;have hξ_M:ξ∈Icc (M:E) (2*(M:E)):=q1 (Ioo_subset_Icc_self hξ_ioo)
 have q3:iteratedDeriv 4 g ξ=iteratedDeriv 4 f ξ:=by
  have hsub:=L4 (hcd ξ hξ_M) (P4 A.poly 4).contDiffAt
  have hP4:iteratedDeriv 4 (fun t=>A.poly.eval t) ξ=0:=by
   rw [L1 A.poly 4 (by have:=A.hdeg;omega) ξ];have hc4:A.poly.coeff 4=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by have:=A.hdeg;omega);rw [hc4,mul_zero]
  change iteratedDeriv 4 (fun t=>f t-A.poly.eval t) ξ=iteratedDeriv 4 f ξ;rw [hsub,hP4,sub_zero]
 have q5:lam/24 <= |T9 α (g ∘ α)|:=by
  rw [hξ_eq,q3];have w1:((4:ℕ).factorial:E)=24:=by norm_num [Nat.factorial]
  rw [w1,abs_div,aop (by norm_num:(0:E) < 24)];exact dlr (hder_lo ξ hξ_M) (by norm_num)
 have q4:|T9 α (g ∘ α)| <= (8/A.len)^4*δ/24:=by
  unfold T9
  have q2:∀ j:Fin 5,
    |∏ i∈Finset.univ.erase j,(α j-α i)| = (A.len/4)^4*((j.1.factorial*(4-j.1).factorial:ℕ):E):=by
   intro j
   fin_cases j
   ·
    change |∏ i∈(Finset.univ:Finset (Fin 5)).erase 0,(α 0-α i)| = _;have he:(Finset.univ:Finset (Fin 5)).erase 0=({1,2,3,4}:Finset (Fin 5)):=by decide
    rw [he];simp only [Finset.prod_insert,Finset.prod_singleton,Finset.mem_insert,Finset.mem_singleton,Fin.reduceEq,or_self,not_false_eq_true,α,Nat.factorial]
    have:|((A.lo:E)+↑(0:Fin 5)*(A.len/4)-((A.lo:E)+↑(1:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(0:Fin 5)*(A.len/4)-((A.lo:E)+↑(2:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(0:Fin 5)*(A.len/4)-((A.lo:E)+↑(3:Fin 5)*(A.len/4))) * ((A.lo:E)+↑(0:Fin 5)*(A.len/4)-((A.lo:E)+↑(4:Fin 5)*(A.len/4)))))| =
      |24*(A.len/4)^4|:=by congr 1;norm_num;ring
    rw [this,aop (by positivity)];push_cast;ring
   ·
    change |∏ i∈(Finset.univ:Finset (Fin 5)).erase 1,(α 1-α i)| = _;have he:(Finset.univ:Finset (Fin 5)).erase 1=({0,2,3,4}:Finset (Fin 5)):=by decide
    rw [he];simp only [Finset.prod_insert,Finset.prod_singleton,Finset.mem_insert,Finset.mem_singleton,Fin.reduceEq,or_self,not_false_eq_true,α,Nat.factorial]
    have:|((A.lo:E)+↑(1:Fin 5)*(A.len/4)-((A.lo:E)+↑(0:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(1:Fin 5)*(A.len/4)-((A.lo:E)+↑(2:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(1:Fin 5)*(A.len/4)-((A.lo:E)+↑(3:Fin 5)*(A.len/4))) * ((A.lo:E)+↑(1:Fin 5)*(A.len/4)-((A.lo:E)+↑(4:Fin 5)*(A.len/4)))))| =
      |-(6*(A.len/4)^4)|:=by congr 1;norm_num;ring
    rw [this,abs_neg,aop (by positivity)];push_cast;ring
   ·
    change |∏ i∈(Finset.univ:Finset (Fin 5)).erase 2,(α 2-α i)| = _;have he:(Finset.univ:Finset (Fin 5)).erase 2=({0,1,3,4}:Finset (Fin 5)):=by decide
    rw [he];simp only [Finset.prod_insert,Finset.prod_singleton,Finset.mem_insert,Finset.mem_singleton,Fin.reduceEq,or_self,not_false_eq_true,α,Nat.factorial]
    have:|((A.lo:E)+↑(2:Fin 5)*(A.len/4)-((A.lo:E)+↑(0:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(2:Fin 5)*(A.len/4)-((A.lo:E)+↑(1:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(2:Fin 5)*(A.len/4)-((A.lo:E)+↑(3:Fin 5)*(A.len/4))) * ((A.lo:E)+↑(2:Fin 5)*(A.len/4)-((A.lo:E)+↑(4:Fin 5)*(A.len/4)))))| =
      |4*(A.len/4)^4|:=by congr 1;norm_num;ring
    rw [this,aop (by positivity)];push_cast;ring
   ·
    change |∏ i∈(Finset.univ:Finset (Fin 5)).erase 3,(α 3-α i)| = _;have he:(Finset.univ:Finset (Fin 5)).erase 3=({0,1,2,4}:Finset (Fin 5)):=by decide
    rw [he];simp only [Finset.prod_insert,Finset.prod_singleton,Finset.mem_insert,Finset.mem_singleton,Fin.reduceEq,or_self,not_false_eq_true,α,Nat.factorial]
    have:|((A.lo:E)+↑(3:Fin 5)*(A.len/4)-((A.lo:E)+↑(0:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(3:Fin 5)*(A.len/4)-((A.lo:E)+↑(1:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(3:Fin 5)*(A.len/4)-((A.lo:E)+↑(2:Fin 5)*(A.len/4))) * ((A.lo:E)+↑(3:Fin 5)*(A.len/4)-((A.lo:E)+↑(4:Fin 5)*(A.len/4)))))| =
      |-(6*(A.len/4)^4)|:=by congr 1;norm_num;ring
    rw [this,abs_neg,aop (by positivity)];push_cast;ring
   ·
    change |∏ i∈(Finset.univ:Finset (Fin 5)).erase 4,(α 4-α i)| = _;have he:(Finset.univ:Finset (Fin 5)).erase 4=({0,1,2,3}:Finset (Fin 5)):=by decide
    rw [he];simp only [Finset.prod_insert,Finset.prod_singleton,Finset.mem_insert,Finset.mem_singleton,Fin.reduceEq,or_self,not_false_eq_true,α,Nat.factorial]
    have:|((A.lo:E)+↑(4:Fin 5)*(A.len/4)-((A.lo:E)+↑(0:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(4:Fin 5)*(A.len/4)-((A.lo:E)+↑(1:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(4:Fin 5)*(A.len/4)-((A.lo:E)+↑(2:Fin 5)*(A.len/4))) * ((A.lo:E)+↑(4:Fin 5)*(A.len/4)-((A.lo:E)+↑(3:Fin 5)*(A.len/4)))))| =
      |24*(A.len/4)^4|:=by congr 1;norm_num;ring
    rw [this,aop (by positivity)];push_cast;ring
  calc
   |∑ j:Fin 5,g (α j)/∏ i∈Finset.univ.erase j,(α j-α i)|
     <= ∑ j:Fin 5,|g (α j)/∏ i∈Finset.univ.erase j,(α j-α i)| :=
    Finset.abs_sum_le_sum_abs _ _
   _ <= ∑ j:Fin 5,δ/((A.len/4)^4*((j.1.factorial*(4-j.1).factorial:ℕ):E)):=by
    apply sls;intro j _;rw [abs_div,q2 j];have q9:|g (α j)| <= δ:=A.hclose (α j) (hα_mem j);exact dlr q9 (by positivity)
   _ = (8/A.len)^4*δ/24:=by
    simp [Fin.sum_univ_five,Nat.factorial];field_simp [q0.ne'];ring
 have q6:A.len^4<=8^4*(δ/lam):=by
  have h1:lam/24<=(8/A.len)^4*δ/24:=q5.trans q4
  have h2:lam<=8^4*δ/A.len^4:=by
   have:(8/A.len)^4*δ=8^4*δ/A.len^4:=by ring
   linarith
  rw [le_div_iff₀ (pow_pos q0 4)] at h2;rw [← mul_div_assoc,le_div_iff₀ hlam];linarith
 have hrp:=rpl (pow_nonneg q0.le 4) q6 (by norm_num:(0:E)<=1/4);rw [← rpn A.len 4,← rpm q0.le] at hrp;rw [mul_rpow (by positivity) (by positivity)] at hrp
 have h8:((8:E)^4)^(1/4:E)=8:=by
  rw [← rpn (8:E) 4,← rpm (by norm_num:(0:E)<=8)];norm_num
 rw [h8] at hrp;norm_num at hrp;exact hrp
lemma T5.card_le {f:E->E} {M:ℕ} {δ:E} (A:T5 f M δ) :
  (A.pts.card:E)<=8*A.len*(A.denom:E)^(-(1/6:E)):=by
 let emb:=A.pts.orderEmbOfFin rfl;let k:=A.pts.card;have q0:(0:E) < (A.denom:E):=by exact_mod_cast A.denom_pos
 have q7:∀ i:ℕ,(hi:i+3 < k) -> (A.denom:E)^(1/6:E)<=((emb ⟨i+3,hi⟩-emb ⟨i,by omega⟩:ℤ):E):=by
  intro i hi;let xs:Fin 4->ℤ:=fun j=>emb ⟨i+j.1,by omega⟩;have q4:StrictMono xs:=fun a b hab=>emb.strictMono (by show i+a.1 < i+b.1;omega);let ms:Fin 4->ℤ:=fun j=>round (f (xs j:E))
  have hev:∀ j,A.poly.eval (xs j:E)=(ms j:E):=fun j =>
   A.heval (xs j) (oem A.pts rfl _)
  have hle:=(L5 A.hdeg xs ms q4 hev).2
  have q5:(0:E)<=((xs 3-xs 0:ℤ):E):=by
   have:xs 0 < xs 3:=q4 (by decide:(0:Fin 4) < 3)
   exact_mod_cast (sub_pos.mpr this).le
  have hrp:=rpl q0.le hle (by norm_num:(0:E)<=1/6);rw [← rpn _ 6,← rpm q5] at hrp;norm_num at hrp;simpa [xs,T5.denom] using hrp
 let m:ℕ:=(k-1)/3;have q9:1<=m:=by have:=A.hcard;dsimp [m,k];omega
 have q1:(m:E)*(A.denom:E)^(1/6:E)<=A.len:=by
  let term:ℕ->E:=fun j =>
   if hj:3*(j+1) < k then
    ((emb ⟨3*(j+1),hj⟩-emb ⟨3*j,by omega⟩:ℤ):E)
   else 0
  have q6:∀ n:ℕ,(hn:n<=m) -> ∑ j∈rg n,term j = ((emb ⟨3*n,by dsimp [m,k] at *;omega⟩-emb ⟨0,by have:=A.hcard;omega⟩:ℤ):E):=by
   intro n hn
   induction n with
   | zero=>simp
   | succ n ih =>
    rw [sum_range_succ,ih (by omega)];have hlt:3*(n+1) < k:=by dsimp [m,k] at *;omega
    simp only [term,hlt,↓reduceDIte];push_cast;ring
  have q2:(m:E)*(A.denom:E)^(1/6:E)<=∑ j∈rg m,term j:=by
   calc
    (m:E)*(A.denom:E)^(1/6:E)=∑ _j∈rg m,(A.denom:E)^(1/6:E):=by simp
    _ <= ∑ j∈rg m,term j:=by
     apply sls;intro j hj;have hj':=mrg.mp hj;have hlt:3*(j+1) < k:=by dsimp [m,k] at *;omega
     simp only [term,hlt,↓reduceDIte];have h:=q7 (3*j) (by omega);simpa [Nat.mul_add,Nat.add_assoc] using h
  have q3:((emb ⟨3*m,by dsimp [m,k];omega⟩ -
    emb ⟨0,by have:=A.hcard;omega⟩:ℤ):E)<=A.len:=by
   have h1:A.lo<=emb ⟨0,by have:=A.hcard;omega⟩ :=min'_le _ _ (oem A.pts rfl _);have h2:emb ⟨3*m,by dsimp [m,k];omega⟩<=A.hi :=le_max' _ _ (oem A.pts rfl _);dsimp [T5.len]
   have:emb ⟨3*m,by dsimp [m,k];omega⟩-emb ⟨0,by have:=A.hcard;omega⟩<=A.hi-A.lo:=by omega
   exact_mod_cast this
  exact q2.trans ((q6 m le_rfl).le.trans q3)
 have q8:(k:E)<=8*(m:E):=by
  have:k<=8*m:=by dsimp [m,k];omega
  exact_mod_cast this
 have hqp:(0:E) < (A.denom:E)^(1/6:E):=rpow_pos_of_pos q0 _;rw [rpow_neg q0.le,← div_eq_mul_inv,le_div_iff₀ hqp]
 calc
  (A.pts.card:E)*(A.denom:E)^(1/6:E)
    <= (8*(m:E))*(A.denom:E)^(1/6:E) :=
   mlr q8 hqp.le
  _ = 8*((m:E)*(A.denom:E)^(1/6:E)):=by ring
  _ <= 8*A.len:=mll q1 (by norm_num)
set_option maxHeartbeats 400000 in
lemma T5.dist_gt_of_not_on_poly {f:E->E} {M:ℕ} {δ lam c:E}
  (hδ:0 < δ) (hlam:0 < lam) (hc:1<=c)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder_lo:∀ t∈Icc (M:E) (2*(M:E)),lam <= |iteratedDeriv 4 f t|)
  (hder_hi:∀ t∈Icc (M:E) (2*(M:E)),|iteratedDeriv 4 f t| <= c*lam)
  (A:T5 f M δ)
  (hq_small:(10^9*c)*(A.denom:E)*δ<=1)
  {n n0:ℤ} (hn:n∈D9 f M δ) (hn0:n0∈A.pts)
  (hnot:A.poly.eval (n:E)≠(round (f (n:E)):E)) :
  A.len*((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)) < |(n:E)-(n0:E)|:=by
 have q0:0 < A.len:=ltl (by norm_num) A.len_ge_four;have u1:(0:E) < (A.denom:E):=by exact_mod_cast A.denom_pos
 have v7:(0:E) < 10^9*c:=by positivity
 let g:E->E:=fun t=>f t-A.poly.eval t
 have w6:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 g t:=fun t ht =>
  (hcd t ht).sub (P4 A.poly 4).contDiffAt
 have q9:∀ t∈Icc (M:E) (2*(M:E)),|iteratedDeriv 4 g t| <= c*lam:=by
  intro t ht;have hsub:=L4 (hcd t ht) (P4 A.poly 4).contDiffAt
  have hP4:iteratedDeriv 4 (fun s=>A.poly.eval s) t=0:=by
   rw [L1 A.poly 4 (by have:=A.hdeg;omega) t];have hc4:A.poly.coeff 4=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by have:=A.hdeg;omega);rw [hc4,mul_zero]
  change |iteratedDeriv 4 (fun s=>f s-A.poly.eval s) t| <= c*lam;rw [hsub,hP4,sub_zero];exact hder_hi t ht
 have w0:1/(3*(A.denom:E)) <= |g (n:E)-g (n0:E)|:=by
  have h1:=S7 A.hasIntDenom n (round (f (n:E))) hnot;have h2:|f (n:E)-(round (f (n:E)):E)| < δ:=(mf.mp hn).2;have h3:|g (n0:E)| < δ:=by dsimp [g];rw [A.heval n0 hn0];exact (mf.mp (A.hsub hn0)).2
  have u4:|A.poly.eval (n:E)-(round (f (n:E)):E)| <=
    |g (n:E)| + |f (n:E)-(round (f (n:E)):E)|:=by
   have:A.poly.eval (n:E)-(round (f (n:E)):E) = -g (n:E)+(f (n:E)-(round (f (n:E)):E)):=by dsimp [g];ring
   rw [this]
   calc
    |-g (n:E)+(f (n:E)-(round (f (n:E)):E))|
        <= |-g (n:E)| + |f (n:E)-(round (f (n:E)):E)|:=abs_add_le _ _
    _ = |g (n:E)| + |f (n:E)-(round (f (n:E)):E)|:=by rw [abs_neg]
  have u3:|g (n:E)| <= |g (n:E)-g (n0:E)| + |g (n0:E)|:=by
   have:g (n:E)=(g (n:E)-g (n0:E))+g (n0:E):=by ring
   conv_lhs=>rw [this]
   exact abs_add_le _ _
  have hq3:2*δ<=2/(3*(A.denom:E)):=by
   rw [le_div_iff₀ (by positivity)];nlinarith
  have w9:1/(A.denom:E)=1/(3*(A.denom:E))+2/(3*(A.denom:E)):=by ring
  change 1/(A.denom:E) <= |A.poly.eval (n:E)-(round (f (n:E)):E)| at h1;linarith
 have q7:c*lam<=4096*c*δ/A.len^4:=by
  have v6:=A.len_le hδ hlam hcd hder_lo;have w4:A.len^4<=(8*(δ/lam)^(1/4:E))^4 :=pow_le_pow_left₀ q0.le v6 4
  have h84:(8*(δ/lam)^(1/4:E))^4=4096*(δ/lam):=by
   rw [mul_pow,← rpn ((δ/lam)^(1/4:E)) 4,← rpm (by positivity)];norm_num
  rw [h84,← mul_div_assoc] at w4;rw [le_div_iff₀ (pow_pos q0 4)];have h1:A.len^4*lam<=4096*δ:=(le_div_iff₀ hlam).mp w4;nlinarith
 have q6:(A.lo:E)+A.len=(A.hi:E):=by dsimp [T5.len];push_cast;ring
 have q5:Icc (A.lo:E) ((A.lo:E)+A.len)⊆Icc (M:E) (2*(M:E)):=by
  rw [q6];intro t ht;have v3:=mfc.mp (mf.mp (A.hsub (Finset.min'_mem A.pts A.nonempty))).1;have v4:=mfc.mp (mf.mp (A.hsub (Finset.max'_mem A.pts A.nonempty))).1
  exact ⟨ltr (by exact_mod_cast v3.1) ht.1,ltr ht.2 (by exact_mod_cast v4.2)⟩
 have w5:(n0:E)∈Icc (A.lo:E) ((A.lo:E)+A.len):=by
  rw [q6];exact ⟨by exact_mod_cast min'_le A.pts n0 hn0,by exact_mod_cast le_max' A.pts n0 hn0⟩
 have v5:∀ t∈Icc (A.lo:E) ((A.lo:E)+A.len),|g t| <= δ:=by
  intro t ht;rw [q6] at ht;exact A.hclose t ht
 obtain ⟨hd1,hd2,hd3⟩:=C2 q0
  (fun t ht=>w6 t (q5 ht)) v5 (fun t ht=>q9 t (q5 ht))
  hδ.le (by positivity) w5
 have u2:(n:E)∈Icc (M:E) (2*(M:E)):=by
  have h:=mfc.mp (mf.mp hn).1;exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
 have v0:(n0:E)∈Icc (M:E) (2*(M:E)):=q5 w5;have v9:=L7 w6 q9 (by positivity) v0 u2;let d:E:=|(n:E)-(n0:E)|;let u:E:=d/A.len;have q2:0<=u:=by positivity
 have q4:d=u*A.len:=by dsimp [u];field_simp [q0.ne']
 have w8:|g (n:E)-g (n0:E)| <= 2*10^7*c*δ*(u+u^2+u^3+u^4):=by
  have u8:|g (n:E)-g (n0:E)| <= d * |deriv g (n0:E)| + d^2/2 * |iteratedDeriv 2 g (n0:E)| + d^3/6 * |iteratedDeriv 3 g (n0:E)| + c*lam*d^4/24:=by
   have hre:g (n:E)-g (n0:E) = (g (n:E)-(g (n0:E)+((n:E)-(n0:E))*deriv g (n0:E) + ((n:E)-(n0:E))^2/2*iteratedDeriv 2 g (n0:E) + ((n:E)-(n0:E))^3/6*iteratedDeriv 3 g (n0:E))) + (((n:E)-(n0:E))*deriv g (n0:E) + ((n:E)-(n0:E))^2/2*iteratedDeriv 2 g (n0:E) + ((n:E)-(n0:E))^3/6*iteratedDeriv 3 g (n0:E)):=by ring
   rw [hre]
   have e1:=abs_add_le
    (g (n:E)-(g (n0:E)+((n:E)-(n0:E))*deriv g (n0:E) + ((n:E)-(n0:E))^2/2*iteratedDeriv 2 g (n0:E) + ((n:E)-(n0:E))^3/6*iteratedDeriv 3 g (n0:E)))
    (((n:E)-(n0:E))*deriv g (n0:E) + ((n:E)-(n0:E))^2/2*iteratedDeriv 2 g (n0:E) + ((n:E)-(n0:E))^3/6*iteratedDeriv 3 g (n0:E))
   have e2:=abs_add_le
    (((n:E)-(n0:E))*deriv g (n0:E) + ((n:E)-(n0:E))^2/2*iteratedDeriv 2 g (n0:E))
    (((n:E)-(n0:E))^3/6*iteratedDeriv 3 g (n0:E))
   have e3:=abs_add_le
    (((n:E)-(n0:E))*deriv g (n0:E))
    (((n:E)-(n0:E))^2/2*iteratedDeriv 2 g (n0:E))
   simp only [abs_mul,abs_div,abs_pow,aop (by norm_num:(0:E) < 2),aop (by norm_num:(0:E) < 6)] at e2 e3;dsimp [d] at v9 ⊢;linarith
  have u5:A.len^3*(c*lam)<=4096*c*δ/A.len:=by
   calc
    A.len^3*(c*lam)<=A.len^3*(4096*c*δ/A.len^4) :=mll q7 (pow_nonneg q0.le 3)
    _ = 4096*c*δ/A.len:=by field_simp [q0.ne']
  have u6:A.len^2*(c*lam)<=4096*c*δ/A.len^2:=by
   calc
    A.len^2*(c*lam)<=A.len^2*(4096*c*δ/A.len^4) :=mll q7 (sq_nonneg A.len)
    _ = 4096*c*δ/A.len^2:=by field_simp [q0.ne']
  have u7:A.len*(c*lam)<=4096*c*δ/A.len^3:=by
   calc
    A.len*(c*lam)<=A.len*(4096*c*δ/A.len^4) :=mll q7 q0.le
    _ = 4096*c*δ/A.len^3:=by field_simp [q0.ne']
  have ht1:d * |deriv g (n0:E)| <= 500000*c*δ*u:=by
   have h1:|deriv g (n0:E)| <= 100*(δ/A.len+4096*c*δ/A.len):=by linarith
   have h2:d * |deriv g (n0:E)| <= (u*A.len)*(100*(δ/A.len+4096*c*δ/A.len)):=by rw [← q4];exact mll h1 (abs_nonneg _)
   have h3:(u*A.len)*(100*(δ/A.len+4096*c*δ/A.len)) = 100*(1+4096*c)*δ*u:=by field_simp [q0.ne']
   rw [h3] at h2;have h4:100*(1+4096*c)<=500000*c:=by linarith
   have h5:100*(1+4096*c)*(δ*u)<=500000*c*(δ*u) :=mlr h4 (mul_nonneg hδ.le q2);linarith
  have ht2:d^2/2 * |iteratedDeriv 2 g (n0:E)| <= 3*10^6*c*δ*u^2:=by
   have h1:|iteratedDeriv 2 g (n0:E)| <= 1000*(δ/A.len^2+4096*c*δ/A.len^2):=by linarith
   have h2:d^2/2 * |iteratedDeriv 2 g (n0:E)| <= ((u*A.len)^2/2)*(1000*(δ/A.len^2+4096*c*δ/A.len^2)):=by rw [← q4];exact mll h1 (by positivity)
   have h3:((u*A.len)^2/2)*(1000*(δ/A.len^2+4096*c*δ/A.len^2)) = 500*(1+4096*c)*δ*u^2:=by field_simp [q0.ne'];ring
   rw [h3] at h2;have h4:500*(1+4096*c)<=3*10^6*c:=by linarith
   have h5:500*(1+4096*c)*(δ*u^2)<=3*10^6*c*(δ*u^2) :=mlr h4 (mul_nonneg hδ.le (sq_nonneg u));linarith
  have ht3:d^3/6 * |iteratedDeriv 3 g (n0:E)| <= 10^7*c*δ*u^3:=by
   have h1:|iteratedDeriv 3 g (n0:E)| <= 10000*(δ/A.len^3+4096*c*δ/A.len^3):=by linarith
   have h2:d^3/6 * |iteratedDeriv 3 g (n0:E)| <= ((u*A.len)^3/6)*(10000*(δ/A.len^3+4096*c*δ/A.len^3)):=by rw [← q4];exact mll h1 (by positivity)
   have h3:((u*A.len)^3/6)*(10000*(δ/A.len^3+4096*c*δ/A.len^3)) = (10000/6)*(1+4096*c)*δ*u^3:=by field_simp [q0.ne']
   rw [h3] at h2;have h4:(10000/6:E)*(1+4096*c)<=10^7*c:=by linarith
   have h5:(10000/6:E)*(1+4096*c)*(δ*u^3)<=10^7*c*(δ*u^3) :=mlr h4 (mul_nonneg hδ.le (pow_nonneg q2 3));linarith
  have ht4:c*lam*d^4/24<=10^4*c*δ*u^4:=by
   have h2:c*lam*d^4/24<=(4096*c*δ/A.len^4)*(u*A.len)^4/24:=by rw [← q4];gcongr
   have h3:(4096*c*δ/A.len^4)*(u*A.len)^4/24=(4096/24)*c*δ*u^4:=by field_simp [q0.ne']
   rw [h3] at h2;have h4:(4096/24:E)*(c*δ*u^4)<=10^4*(c*δ*u^4) :=mlr (by norm_num) (by positivity);linarith
  have q3:0<=c*δ:=by positivity
  have h1:500000*(c*δ*u)<=2*10^7*(c*δ*u) :=mlr (by norm_num) (mul_nonneg q3 q2);have h2:3*10^6*(c*δ*u^2)<=2*10^7*(c*δ*u^2) :=mlr (by norm_num) (mul_nonneg q3 (sq_nonneg u))
  have h3:10^7*(c*δ*u^3)<=2*10^7*(c*δ*u^3) :=mlr (by norm_num) (mul_nonneg q3 (pow_nonneg q2 3));have h4:10^4*(c*δ*u^4)<=2*10^7*(c*δ*u^4) :=mlr (by norm_num) (mul_nonneg q3 (pow_nonneg q2 4));linarith
 have q8:1 < (10^9*c)*(A.denom:E)*δ*max u (u^4):=by
  have w1:u+u^2+u^3+u^4<=4*max u (u^4):=by
   by_cases hu1:u<=1
   ·
    have h2:u^2<=u:=by nlinarith
    have h3:u^3<=u:=by nlinarith
    have h4:u^4<=u:=by nlinarith
    linarith [lml u (u^4)]
   ·
    push Not at hu1
    have h12:u<=u^2:=by nlinarith
    have h23:u^2<=u^3:=by nlinarith
    have h34:u^3<=u^4:=by nlinarith
    linarith [lmr u (u^4)]
  have w7:1/(3*(A.denom:E))<=8*10^7*c*δ*max u (u^4):=by
   have h1:=w0.trans w8
   have:2*10^7*c*δ*(u+u^2+u^3+u^4) <= 2*10^7*c*δ*(4*max u (u^4)) :=mll w1 (by positivity)
   linarith
  have u0:1<=24*10^7*c*(A.denom:E)*δ*max u (u^4):=by
   have hm:=(div_le_iff₀ (by positivity:(0:E) < 3*(A.denom:E))).mp w7;linarith
  have v1:0 < max u (u^4):=by
   by_contra hle
   push Not at hle
   have:24*10^7*c*(A.denom:E)*δ*max u (u^4)<=0 :=mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
   linarith
  have hcqδ:0 < c*(A.denom:E)*δ*max u (u^4):=by positivity
  linarith
 have v2:1 < max u (u^4):=by
  have hnn:0<=max u (u^4):=ltr q2 (lml _ _);nlinarith
 have v8:1 < u:=by
  by_contra hle
  push Not at hle
  have h2:u^2<=1:=by nlinarith
  have h4:u^4<=1:=by nlinarith
  have:max u (u^4)<=1:=max_le hle h4
  linarith
 have w2:max u (u^4)=u^4:=by
  apply max_eq_right;have h12:u<=u^2:=by nlinarith
  have h24:u^2<=u^4:=by nlinarith
  linarith
 rw [w2] at q8;have q1:0 < (10^9*c)*(A.denom:E)*δ:=by positivity
 have w3:((10^9*c)*(A.denom:E)*δ)⁻¹ < u^4:=by rw [inv_lt_iff_one_lt_mul₀' q1];exact q8
 have hrp:=Real.rpow_lt_rpow (by positivity) w3 (by norm_num:(0:E) < 1/4);rw [Real.inv_rpow q1.le,← rpow_neg q1.le] at hrp;rw [← rpn u 4,← rpm q2] at hrp;norm_num at hrp;change A.len*((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)) < d
 rw [q4];nlinarith
lemma Q6 {P Q:Polynomial E} (hP:P.natDegree<=3)
  (hQ:Q.natDegree<=3) (hne:P≠Q) (S:Finset ℤ) :
  (S.filter (fun (n:ℤ)=>P.eval (n:E)=Q.eval (n:E))).card<=3:=by
 let R:=P-Q;have q3:R≠0:=sub_ne_zero.mpr hne;have q4:R.natDegree<=3:=(Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)
 have hsub:((S.filter (fun (n:ℤ)=>P.eval (n:E)=Q.eval (n:E))).image (fun n:ℤ=>(n:E))).val ⊆
   R.roots:=by
  intro x hx;rw [Finset.mem_val,mim] at hx;rcases hx with ⟨n,hn,rfl⟩;rw [Polynomial.mem_roots q3,Polynomial.IsRoot.def,Polynomial.eval_sub,(mf.mp hn).2,sub_self]
 have q2:((S.filter (fun (n:ℤ)=>P.eval (n:E)=Q.eval (n:E))).image (fun n:ℤ=>(n:E))).card = (S.filter (fun (n:ℤ)=>P.eval (n:E)=Q.eval (n:E))).card :=cii _ Int.cast_injective
 have q1:((S.filter (fun (n:ℤ)=>P.eval (n:E)=Q.eval (n:E))).image (fun n:ℤ=>(n:E))).card <= R.roots.card:=by simpa [Finset.card] using Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
 have q0:R.roots.card<=R.natDegree:=Polynomial.card_roots' R;omega
lemma T5.order_and_sep {f:E->E} {M:ℕ} {δ lam c:E}
  (hδ:0 < δ) (hlam:0 < lam) (hc:1<=c)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder_lo:∀ t∈Icc (M:E) (2*(M:E)),lam <= |iteratedDeriv 4 f t|)
  (hder_hi:∀ t∈Icc (M:E) (2*(M:E)),|iteratedDeriv 4 f t| <= c*lam)
  (A B:T5 f M δ)
  (hAq:(10^9*c)*(A.denom:E)*δ<=1)
  (hBq:(10^9*c)*(B.denom:E)*δ<=1)
  (hne:A.poly≠B.poly) :
  (A.lo < B.lo/\A.hi < B.hi /\ A.len*((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)) < ((B.hi-A.hi:ℤ):E)) \/
  (B.lo < A.lo/\B.hi < A.hi /\ B.len*((10^9*c)*(B.denom:E)*δ)^(-(1/4:E)) < ((A.hi-B.hi:ℤ):E)):=by
 have v2:∃ nA∈A.pts,B.poly.eval (nA:E)≠(round (f (nA:E)):E):=by
  by_contra hall
  push Not at hall
  have hle:=Q6 A.hdeg B.hdeg hne A.pts
  have heq:A.pts.filter (fun (n:ℤ)=>A.poly.eval (n:E)=B.poly.eval (n:E))=A.pts:=by
   ext n;simp only [mf,and_iff_left_iff_imp];intro hn;rw [A.heval n hn,hall n hn]
  rw [heq] at hle
  have:=A.hcard;omega
 have v1:∃ nB∈B.pts,A.poly.eval (nB:E)≠(round (f (nB:E)):E):=by
  by_contra hall
  push Not at hall
  have hle:=Q6 B.hdeg A.hdeg hne.symm B.pts
  have heq:B.pts.filter (fun (n:ℤ)=>B.poly.eval (n:E)=A.poly.eval (n:E))=B.pts:=by
   ext n;simp only [mf,and_iff_left_iff_imp];intro hn;rw [B.heval n hn,hall n hn]
  rw [heq] at hle
  have:=B.hcard;omega
 obtain ⟨nA,hnA_mem,hnA_not⟩:=v2;obtain ⟨nB,hnB_mem,hnB_not⟩:=v1
 have q1:0 < (10^9*c)*(A.denom:E)*δ:=by
  have:(0:E) < (A.denom:E):=by exact_mod_cast A.denom_pos
  positivity
 have q0:0 < (10^9*c)*(B.denom:E)*δ:=by
  have:(0:E) < (B.denom:E):=by exact_mod_cast B.denom_pos
  positivity
 have w7:(1:E)<=((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)):=by
  rw [rpow_neg q1.le]
  have w5:((10^9*c)*(A.denom:E)*δ)^(1/4:E)<=1:=by
   calc
    ((10^9*c)*(A.denom:E)*δ)^(1/4:E)<=(1:E)^(1/4:E) :=rpl q1.le hAq (by norm_num)
    _ = 1:=Real.one_rpow _
  exact one_le_inv₀ (rpow_pos_of_pos q1 _) |>.mpr w5
 have w6:(1:E)<=((10^9*c)*(B.denom:E)*δ)^(-(1/4:E)):=by
  rw [rpow_neg q0.le]
  have w5:((10^9*c)*(B.denom:E)*δ)^(1/4:E)<=1:=by
   calc
    ((10^9*c)*(B.denom:E)*δ)^(1/4:E)<=(1:E)^(1/4:E) :=rpl q0.le hBq (by norm_num)
    _ = 1:=Real.one_rpow _
  exact one_le_inv₀ (rpow_pos_of_pos q0 _) |>.mpr w5
 have q8:0 < A.len:=ltl (by norm_num) A.len_ge_four;have q7:0 < B.len:=ltl (by norm_num) B.len_ge_four
 have w8:nB < A.lo\/A.hi < nB:=by
  by_contra hmid
  push Not at hmid
  have hd:A.len*((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)) < |(nB:E)-(A.lo:E)| := A.dist_gt_of_not_on_poly hδ hlam hc hcd hder_lo hder_hi hAq
    (B.hsub hnB_mem) (Finset.min'_mem A.pts A.nonempty) hnB_not
  have q6:|(nB:E)-(A.lo:E)| <= A.len:=by
   rw [aon (by exact_mod_cast sub_nonneg.mpr hmid.1)];dsimp [T5.len];exact_mod_cast (sub_le_sub_right hmid.2 A.lo)
  have:A.len<=A.len*((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)) :=le_mul_of_one_le_right q8.le w7
  linarith
 have q5:nA < B.lo\/B.hi < nA:=by
  by_contra hmid
  push Not at hmid
  have hd:B.len*((10^9*c)*(B.denom:E)*δ)^(-(1/4:E)) < |(nA:E)-(B.lo:E)| := B.dist_gt_of_not_on_poly hδ hlam hc hcd hder_lo hder_hi hBq
    (A.hsub hnA_mem) (Finset.min'_mem B.pts B.nonempty) hnA_not
  have q6:|(nA:E)-(B.lo:E)| <= B.len:=by
   rw [aon (by exact_mod_cast sub_nonneg.mpr hmid.1)];dsimp [T5.len];exact_mod_cast (sub_le_sub_right hmid.2 B.lo)
  have:B.len<=B.len*((10^9*c)*(B.denom:E)*δ)^(-(1/4:E)) :=le_mul_of_one_le_right q7.le w6
  linarith
 have w4:A.lo<=nA:=min'_le _ _ hnA_mem;have q3:nA<=A.hi:=le_max' _ _ hnA_mem;have w3:B.lo<=nB:=min'_le _ _ hnB_mem;have q2:nB<=B.hi:=le_max' _ _ hnB_mem;rcases w8 with hBn_lt | hBn_gt
 ·
  have q9:B.lo < A.lo:=lt_of_le_of_lt w3 hBn_lt
  have q4:B.hi < nA:=by
   rcases q5 with h | h
   · omega
   · exact h
  have w0:B.hi < A.hi:=ltl q4 q3;right;refine ⟨q9,w0,?_⟩
  have hd:B.len*((10^9*c)*(B.denom:E)*δ)^(-(1/4:E)) < |(nA:E)-(B.hi:E)| := B.dist_gt_of_not_on_poly hδ hlam hc hcd hder_lo hder_hi hBq
    (A.hsub hnA_mem) (Finset.max'_mem B.pts B.nonempty) hnA_not
  have v0:|(nA:E)-(B.hi:E)| <= ((A.hi-B.hi:ℤ):E):=by
   rw [aop (by exact_mod_cast sub_pos.mpr q4)];exact_mod_cast sub_le_sub_right q3 B.hi
  linarith
 ·
  have w2:A.hi < B.hi:=ltl hBn_gt q2
  have w9:nA < B.lo:=by
   rcases q5 with h | h
   · exact h
   · omega
  have w1:A.lo < B.lo:=lt_of_le_of_lt w4 w9;left;refine ⟨w1,w2,?_⟩
  have hd:A.len*((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)) < |(nB:E)-(A.hi:E)| := A.dist_gt_of_not_on_poly hδ hlam hc hcd hder_lo hder_hi hAq
    (B.hsub hnB_mem) (Finset.max'_mem A.pts A.nonempty) hnB_not
  have v0:|(nB:E)-(A.hi:E)| <= ((B.hi-A.hi:ℤ):E):=by
   rw [aop (by exact_mod_cast sub_pos.mpr hBn_gt)];exact_mod_cast sub_le_sub_right q2 A.hi
  linarith
lemma G6 {f:E->E} {M:ℕ} {δ lam:E}
  (hlam:0 < lam)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder_lo:∀ t∈Icc (M:E) (2*(M:E)),lam <= |iteratedDeriv 4 f t|)
  {P:Polynomial E} (hdeg:P.natDegree<=3)
  (hcard17:17<=((D9 f M δ).filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card) :
  ∃ A:T5 f M δ,A.poly=P /\ ((D9 f M δ).filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card<=4*A.pts.card:=by
 classical
 let SP:=(D9 f M δ).filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E));let r:=SP.card;let emb:=SP.orderEmbOfFin rfl
 let B:Finset (Fin (r-1)):=Finset.univ.filter (fun i =>
  ∃ x∈Ioo (emb ⟨i.1,by omega⟩:E) (emb ⟨i.1+1,by omega⟩:E),δ < |f x-P.eval x|)
 have z4:B.card<=3:=K9 hlam hcd hder_lo hdeg emb emb.strictMono
  (fun i=>(mf.mp (oem SP rfl i)).1)
  (fun i=>(mf.mp (oem SP rfl i)).2)
 let cuts:Finset ℕ:=({0,r}:Finset ℕ)∪B.image (fun i=>i.1+1);have v8:0∈cuts:=Finset.mem_union_left _ (by simp);have v4:r∈cuts:=Finset.mem_union_left _ (by simp)
 have q2:∀ c∈cuts,c<=r:=by
  intro c hc;rcases Finset.mem_union.mp hc with h | h
  ·
   simp only [Finset.mem_insert,Finset.mem_singleton] at h;rcases h with rfl | rfl <;> omega
  ·
   rcases mim.mp h with ⟨i,_,rfl⟩;omega
 have w7:cuts.card<=5:=by
  calc
   cuts.card<=({0,r}:Finset ℕ).card+(B.image (fun i=>i.1+1)).card:=Finset.card_union_le _ _
   _ <= 2+B.card:=Nat.add_le_add Finset.card_le_two card_image_le
   _ <= 5:=by omega
 have u9:17<=r:=hcard17
 have w8:2<=cuts.card:=by
  have hsub:({0,r}:Finset ℕ)⊆cuts:=Finset.subset_union_left;have u2:(0:ℕ)≠r:=by omega
  have h2:({0,r}:Finset ℕ).card=2:=Finset.card_pair u2;exact h2 ▸ clc hsub
 let m:=cuts.card-1;have z0:1<=m:=by omega
 have u4:m<=4:=by omega
 let cEmb:=cuts.orderEmbOfFin rfl
 have hc0:cEmb ⟨0,by omega⟩=0:=by
  have u8:(0:ℕ)∈Set.range cEmb:=by
   rw [Finset.range_orderEmbOfFin cuts rfl];exact v8
  rcases u8 with ⟨j,hj⟩;have hle:cEmb ⟨0,by omega⟩<=cEmb j:=cEmb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1));omega
 have hcm:cEmb ⟨m,by omega⟩=r:=by
  have w5:=oem cuts rfl ⟨m,by omega⟩;have hle:cEmb ⟨m,by omega⟩<=r:=q2 _ w5
  have u3:r∈Set.range cEmb:=by
   rw [Finset.range_orderEmbOfFin cuts rfl];exact v4
  rcases u3 with ⟨j,hj⟩
  have hge:cEmb j<=cEmb ⟨m,by omega⟩:=cEmb.monotone (show j<=⟨m,by omega⟩ by
   have:=j.2;exact Fin.mk_le_mk.mpr (by omega))
  omega
 let gap:ℕ->ℕ:=fun j=>if hj:j < m then cEmb ⟨j+1,by omega⟩-cEmb ⟨j,by omega⟩ else 0
 have q8:∑ j∈rg m,gap j=r:=by
  have v9:∀ k:ℕ,(hk:k<=m) -> ∑ j∈rg k,gap j=cEmb ⟨k,by omega⟩-cEmb ⟨0,by omega⟩:=by
   intro k hk
   induction k with
   | zero=>simp
   | succ k ih =>
    rw [sum_range_succ,ih (by omega)];have u5:k < m:=by omega
    have v1:gap k=cEmb ⟨k+1,by omega⟩-cEmb ⟨k,by omega⟩:=dif_pos u5;rw [v1];have h1:cEmb ⟨0,by omega⟩<=cEmb ⟨k,by omega⟩ :=cEmb.monotone (show (⟨0,_⟩:Fin cuts.card)<=⟨k,_⟩ by simp)
    have h2:cEmb ⟨k,by omega⟩<=cEmb ⟨k+1,by omega⟩ :=cEmb.monotone (show (⟨k,_⟩:Fin cuts.card)<=⟨k+1,_⟩ by simp);omega
  rw [v9 m le_rfl,hc0,hcm,Nat.sub_zero]
 obtain ⟨j0,hj0_mem,hj0_max⟩:=Finset.exists_max_image (rg m)
  gap (Finset.nonempty_range_iff.mpr (by omega))
 have v7:j0 < m:=mrg.mp hj0_mem;let L:=cEmb ⟨j0+1,by omega⟩-cEmb ⟨j0,by omega⟩;have u7:gap j0=L:=dif_pos v7
 have w3:r<=4*L:=by
  calc
   r=∑ j∈rg m,gap j:=q8.symm
   _ <= ∑ _j∈rg m,L:=by
    apply sls;intro j hj;have h:=hj0_max j hj;rwa [u7] at h
   _ = m*L:=by simp
   _ <= 4*L:=Nat.mul_le_mul_right L u4
 have z3:5<=L:=by omega
 let loIdx:=cEmb ⟨j0,by omega⟩;let q0:=cEmb ⟨j0+1,by omega⟩;have q3:loIdx < q0:=cEmb.strictMono (show (⟨j0,_⟩:Fin cuts.card) < ⟨j0+1,_⟩ by simp);have u6:q0<=r:=q2 _ (oem cuts rfl _)
 let idxSet:Finset (Fin r):=Finset.univ.filter (fun i=>loIdx<=i.1/\i.1 < q0);let pts:Finset ℤ:=idxSet.image emb
 have w0:pts.card=L:=by
  rw [cii _ emb.injective]
  have z2:idxSet.card=(Finset.Ico loIdx q0).card:=by
   apply Finset.card_bij (fun i _=>i.1)
   ·
    intro i hi;simp only [idxSet,mf,muv,true_and] at hi;exact mfo.mpr hi
   · intro i1 _ i2 _ h;exact Fin.ext h
   ·
    intro k hk;rw [mfo] at hk;exact ⟨⟨k,by omega⟩,by simp [idxSet,hk.1,hk.2],rfl⟩
  rw [z2,Nat.card_Ico]
 have w4:pts⊆D9 f M δ:=by
  intro n hn;rcases mim.mp hn with ⟨i,_,rfl⟩;exact (mf.mp (oem SP rfl i)).1
 have q9:∀ n∈pts,P.eval (n:E)=(round (f (n:E)):E):=by
  intro n hn;rcases mim.mp hn with ⟨i,_,rfl⟩;exact (mf.mp (oem SP rfl i)).2
 have w1:∀ i:ℕ,(hi1:loIdx<=i)->(hi2:i+1 < q0) -> ∀ x∈Ioo (emb ⟨i,by omega⟩:E) (emb ⟨i+1,by omega⟩:E),|f x-P.eval x| <= δ:=by
  intro i hi1 hi2 x hx
  by_contra hgt
  push Not at hgt
  have hiB:(⟨i,by omega⟩:Fin (r-1))∈B:=by
   simp only [B,mf,muv,true_and];exact ⟨x,hx,hgt⟩
  have z1:i+1∈cuts:=Finset.mem_union_right _ (mim.mpr ⟨⟨i,by omega⟩,hiB,rfl⟩)
  have hex:∃ t:Fin cuts.card,cEmb t=i+1:=by
   have w5:i+1∈Set.range cEmb:=by
    rw [Finset.range_orderEmbOfFin cuts rfl];exact z1
   rcases w5 with ⟨t,ht⟩;exact ⟨t,ht⟩
  obtain ⟨t,ht⟩:=hex
  have u1:(⟨j0,by omega⟩:Fin cuts.card) < t:=by
   by_contra hle;push Not at hle
   have:=cEmb.monotone hle;omega
  have u0:t < (⟨j0+1,by omega⟩:Fin cuts.card):=by
   by_contra hle;push Not at hle
   have:=cEmb.monotone hle;omega
  have h1:j0 < t.1:=u1;have h2:t.1 < j0+1:=u0;omega
 have q7:pts.Nonempty:=card_pos.mp (by omega)
 have w9:pts.min' q7=emb ⟨loIdx,by omega⟩:=by
  apply le_antisymm
  ·
    exact min'_le pts _ (mim.mpr ⟨⟨loIdx,by omega⟩,
    by simp [idxSet,q3],rfl⟩)
  ·
   apply Finset.le_min';intro y hy;rcases mim.mp hy with ⟨i,hi,rfl⟩;simp only [idxSet,mf,muv,true_and] at hi;exact emb.monotone (show (⟨loIdx,_⟩:Fin r)<=i from hi.1)
 have v0:pts.max' q7=emb ⟨q0-1,by omega⟩:=by
  apply le_antisymm
  ·
   apply Finset.max'_le;intro y hy;rcases mim.mp hy with ⟨i,hi,rfl⟩;simp only [idxSet,mf,muv,true_and] at hi;exact emb.monotone (show i<=(⟨q0-1,_⟩:Fin r) by show i.1<=q0-1;omega)
  ·
    exact le_max' pts _ (mim.mpr ⟨⟨q0-1,by omega⟩,
    by simp [idxSet];omega,rfl⟩)
 have hclose:∀ x∈Icc ((pts.min' (card_pos.mp (by omega)):ℤ):E)
      ((pts.max' (card_pos.mp (by omega)):ℤ):E),
   |f x-P.eval x| <= δ:=by
  intro x hx;rw [w9,v0] at hx
  by_cases hhit:∃ k:ℕ,∃ hk:k < r,loIdx<=k/\k < q0/\x=(emb ⟨k,hk⟩:E)
  ·
   rcases hhit with ⟨k,hk,h1,h2,rfl⟩;have w5:=oem SP rfl ⟨k,hk⟩;have hfl:=mf.mp w5;rw [hfl.2];exact (mf.mp hfl.1).2.le
  ·
   let K:=(Finset.Ico loIdx q0).filter (fun k =>
    if hk:k < r then (emb ⟨k,hk⟩:E)<=x else False)
   have v3:loIdx∈K:=by
    simp only [K,mf,mfo];exact ⟨⟨le_rfl,q3⟩,by simp [show loIdx < r by omega,hx.1]⟩
   let k0:=K.max' ⟨loIdx,v3⟩;have q5:k0∈K:=Finset.max'_mem K ⟨loIdx,v3⟩;simp only [K,mf,mfo] at q5;have q4:k0 < r:=by omega
   have v5:(emb ⟨k0,q4⟩:E)<=x:=by simpa [q4] using q5.2
   have w6:(emb ⟨k0,q4⟩:E) < x :=lt_of_le_of_ne v5 (fun he=>hhit ⟨k0,q4,q5.1.1,q5.1.2,he.symm⟩)
   have q1:k0+1 < q0:=by
    by_contra hge
    have v6:k0=q0-1:=by omega
    have v2:emb ⟨k0,q4⟩=emb ⟨q0-1,by omega⟩:=by congr 1;exact Fin.ext v6
    rw [v2] at w6;linarith [hx.2]
   have q6:x < (emb ⟨k0+1,by omega⟩:E):=by
    by_contra hle
    push Not at hle
    have w2:k0+1∈K:=by
     simp only [K,mf,mfo];exact ⟨⟨by omega,q1⟩,by simp [show k0+1 < r by omega,hle]⟩
    have:=le_max' K (k0+1) w2
    omega
   exact w1 k0 q5.1.1 q1 x ⟨w6,q6⟩
 refine ⟨⟨pts,P,w4,hdeg,by omega,q9,hclose⟩,rfl,?_⟩;simpa [SP,w0] using w3
set_option maxHeartbeats 800000 in
theorem C4 {f:E->E} {M:ℕ} {δ lam c:E}
  (_hM:1<=M) (hδ:0 < δ) (_hδ_le:δ<=1/4) (hlam:0 < lam) (hc:1<=c)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder_lo:∀ t∈Icc (M:E) (2*(M:E)),lam <= |iteratedDeriv 4 f t|)
  (hder_hi:∀ t∈Icc (M:E) (2*(M:E)),|iteratedDeriv 4 f t| <= c*lam) :
  ((D9 f M δ).card:E) <= 2000*c * ((M:E)*lam^(1/10:E) + (M:E)*δ^(1/6:E) + (δ/lam)^(1/4:E)+1):=by
 classical
 let S:Finset ℤ:=D9 f M δ;let a4:E:=10^9*c;have q0:0 < a4:=by positivity
 let mkPoly:Finset ℤ->Polynomial E:=fun T =>
  if h:T.card=4 then
   let e:=T.orderEmbOfFin h
   D6 (fun i=>(e i:E)) (fun i=>(round (f (e i:E)):E))
  else 0
 let candPolys:Finset (Polynomial E):=(S.powersetCard 4).image mkPoly
 let goodPolys:Finset (Polynomial E):=candPolys.filter (fun P =>
  P.natDegree<=3 /\
  17<=(S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card /\
  Q0 P/\a4*(D5 P:E)*δ<=1)
 have w7:∀ P:Polynomial E,P.natDegree<=3 -> 4<=(S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card->P∈candPolys:=by
  intro P hdeg h4;let SP:Finset ℤ:=S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E));obtain ⟨T,hT_sub,hT_card⟩:=Finset.exists_subset_card_eq h4;have r0:T⊆S:=hT_sub.trans (filter_subset _ _)
  refine mim.mpr ⟨T,Finset.mem_powersetCard.mpr ⟨r0,hT_card⟩,?_⟩;simp only [mkPoly,hT_card,↓reduceDIte];let e:=T.orderEmbOfFin hT_card
  have k6:Function.Injective (fun i:Fin 4=>(e i:E)):=by
   intro i j hij;exact e.injective (Int.cast_injective hij)
  have hev:∀ i:Fin 4,P.eval (e i:E)=(round (f (e i:E)):E):=fun i =>
   (mf.mp (hT_sub (oem T hT_card i))).2
  exact (Q2 _ _ k6 P hdeg hev).symm
 let S0:Finset ℤ:=S.filter (fun (n:ℤ)=>∃ P∈goodPolys,P.eval (n:E)=(round (f (n:E)):E));let T0:Finset ℤ:=S.filter (fun (n:ℤ)=>¬ ∃ P∈goodPolys,P.eval (n:E)=(round (f (n:E)):E));have u2:S.card=S0.card+T0.card:=(Finset.card_filter_add_card_filter_not _).symm
 have u0:a4^(1/6:E)<=32*c:=by
  have h1:a4^(1/6:E)=(10^9:E)^(1/6:E)*c^(1/6:E):=by dsimp [a4];exact mul_rpow (by positivity) (by linarith)
  rw [h1]
  have h10:(10^9:E)^(1/6:E)<=32:=by
   have hle:(10^9:E)<=(32:E)^(6:ℕ):=by norm_num
   have hrp:=rpl (by positivity) hle (by norm_num:(0:E)<=1/6);rw [← rpn (32:E) 6,← rpm (by norm_num)] at hrp;have h6:((6:ℕ):E)*(1/6:E)=1:=by norm_num
   rw [h6,rpow_one] at hrp;exact hrp
  have k8:c^(1/6:E)<=c:=by
   calc
    c^(1/6:E)<=c^(1:E):=rpe hc (by norm_num)
    _ = c:=rpow_one c
  exact mul_le_mul h10 k8 (rpow_nonneg (by linarith) _) (by norm_num)
 have v9:(c*lam)^(1/10:E)<=c*lam^(1/10:E):=by
  rw [mul_rpow (by linarith) hlam.le]
  have k9:c^(1/10:E)<=c:=by
   calc
    c^(1/10:E)<=c^(1:E):=rpe hc (by norm_num)
    _ = c:=rpow_one c
  exact mlr k9 (rpow_nonneg hlam.le _)
 have e6:(S0.card:E)<=32*a4^(1/6:E)*(M:E)*δ^(1/6:E) + 256*(δ/lam)^(1/4:E):=by
  have z1:∀ P:Polynomial E,P∈goodPolys -> ∃ A:T5 f M δ,A.poly=P /\ (S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card<=4*A.pts.card:=by
   intro P hP;have hfl:=(mf.mp hP).2;exact G6 hlam hcd hder_lo hfl.1 hfl.2.1
  choose arc harc_poly harc_card using z1
  have q7:(S0.card:E)<=4*∑ P∈goodPolys.attach,((arc P.1 P.2).pts.card:E):=by
   have hsub:S0⊆goodPolys.biUnion (fun P=>S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))):=by
    intro n hn;rcases mf.mp hn with ⟨hnS,P,hP,hev⟩;exact mbu.mpr ⟨P,hP,mf.mpr ⟨hnS,hev⟩⟩
   have h1:S0.card<=∑ P∈goodPolys,(S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card :=(clc hsub).trans card_biUnion_le
   have h2:∑ P∈goodPolys,(S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card = ∑ P∈goodPolys.attach,(S.filter (fun (n:ℤ)=>P.1.eval (n:E)=(round (f (n:E)):E))).card :=(Finset.sum_attach goodPolys _).symm
   have h3:∑ P∈goodPolys.attach,(S.filter (fun (n:ℤ)=>P.1.eval (n:E)=(round (f (n:E)):E))).card <= ∑ P∈goodPolys.attach,4*(arc P.1 P.2).pts.card :=sls (fun P _=>harc_card P.1 P.2);rw [← mul_sum] at h3
   have k3:S0.card<=4*∑ P∈goodPolys.attach,(arc P.1 P.2).pts.card:=h1.trans (h2 ▸ h3);exact_mod_cast k3
  let loMap:{P // P∈goodPolys}->ℤ:=fun P=>(arc P.1 P.2).lo
  have u9:Function.Injective loMap:=by
   intro P1 P2 heq
   by_contra hne
   have q3:(arc P1.1 P1.2).poly≠(arc P2.1 P2.2).poly:=by rw [harc_poly P1.1 P1.2,harc_poly P2.1 P2.2];exact Subtype.coe_ne_coe.mpr hne
   have hq1:a4*((arc P1.1 P1.2).denom:E)*δ<=1:=by dsimp [T5.denom];rw [harc_poly];exact (mf.mp P1.2).2.2.2.2
   have hq2:a4*((arc P2.1 P2.2).denom:E)*δ<=1:=by dsimp [T5.denom];rw [harc_poly];exact (mf.mp P2.2).2.2.2.2
   dsimp [loMap] at heq
   rcases T5.order_and_sep hδ hlam hc hcd hder_lo hder_hi (arc P1.1 P1.2) (arc P2.1 P2.2)
      hq1 hq2 q3 with ⟨hlt,_,_⟩ | ⟨hlt,_,_⟩ <;> omega
  let loSet:Finset ℤ:=goodPolys.attach.image loMap;let m:=loSet.card
  by_cases hm0:m=0
  ·
   have e1:goodPolys.attach=∅:=by rw [Finset.card_eq_zero,Finset.image_eq_empty] at hm0;exact hm0
   rw [e1,Finset.sum_empty,mul_zero] at q7;exact q7.trans (by positivity)
  ·
   have q4:0 < m:=Nat.pos_of_ne_zero hm0;let emb:=loSet.orderEmbOfFin rfl
   have k1:∀ i:Fin m,∃ P:{P // P∈goodPolys},loMap P=emb i:=by
    intro i;have u8:=oem loSet rfl i;rcases mim.mp u8 with ⟨P,_,hP⟩;exact ⟨P,hP⟩
   choose Pseq hPseq using k1
   have q6:Function.Injective Pseq:=by
    intro i j h
    have:emb i=emb j:=by rw [← hPseq i,← hPseq j,h]
    exact emb.injective this
   have u5:∑ P∈goodPolys.attach,((arc P.1 P.2).pts.card:E) = ∑ i:Fin m,((arc (Pseq i).1 (Pseq i).2).pts.card:E):=by
    symm
    apply Finset.sum_nbij Pseq
    · intro i _;exact Finset.mem_attach _ _
    · intro i _ j _ h;exact q6 h
    ·
      intro P _;have u8:loMap P∈(loSet:Set ℤ):=mim.mpr ⟨P,Finset.mem_attach _ _,rfl⟩;rw [← Finset.range_orderEmbOfFin loSet rfl] at u8;rcases Set.mem_range.mp u8 with ⟨i,hi⟩;exact ⟨i,muv _,u9 ((hPseq i).trans hi)⟩
    · intro _ _;rfl
   have v1:∀ i:ℕ,(hi:i+1 < m) -> ((arc (Pseq ⟨i,by omega⟩).1 (Pseq ⟨i,by omega⟩).2).pts.card:E) <= 8*a4^(1/6:E)*δ^(1/6:E) * (((arc (Pseq ⟨i+1,hi⟩).1 (Pseq ⟨i+1,hi⟩).2).hi -
          (arc (Pseq ⟨i,by omega⟩).1 (Pseq ⟨i,by omega⟩).2).hi:ℤ):E):=by
    intro i hi;set A:=arc (Pseq ⟨i,by omega⟩).1 (Pseq ⟨i,by omega⟩).2;set B:=arc (Pseq ⟨i+1,hi⟩).1 (Pseq ⟨i+1,hi⟩).2
    have k5:A.lo < B.lo:=by
      change loMap (Pseq ⟨i,by omega⟩) < loMap (Pseq ⟨i+1,hi⟩);rw [hPseq,hPseq];exact emb.strictMono (by show i < i+1;omega)
    have q3:A.poly≠B.poly:=by
      intro heq
      have j3:Pseq ⟨i,by omega⟩=Pseq ⟨i+1,hi⟩:=by
       apply Subtype.ext;rw [← harc_poly (Pseq ⟨i,by omega⟩).1 (Pseq ⟨i,by omega⟩).2,← harc_poly (Pseq ⟨i+1,hi⟩).1 (Pseq ⟨i+1,hi⟩).2];exact heq
      have:=q6 j3
      simp at this
    have hqA:a4*(A.denom:E)*δ<=1:=by dsimp [A,T5.denom];rw [harc_poly];exact (mf.mp (Pseq ⟨i,by omega⟩).2).2.2.2.2
    have hqB:a4*(B.denom:E)*δ<=1:=by dsimp [B,T5.denom];rw [harc_poly];exact (mf.mp (Pseq ⟨i+1,hi⟩).2).2.2.2.2
    have j9:A.len*(a4*(A.denom:E)*δ)^(-(1/4:E)) < ((B.hi-A.hi:ℤ):E):=by
      rcases T5.order_and_sep hδ hlam hc hcd hder_lo hder_hi A B hqA hqB q3 with
       ⟨_,_,h⟩ | ⟨hcontra,_,_⟩
      · exact h
      · omega
    have e3:=A.card_le;have q2:(0:E) < (A.denom:E):=by exact_mod_cast A.denom_pos
    have q8:0 < A.len:=ltl (by norm_num) A.len_ge_four
    have o3:(A.denom:E)^(-(1/6:E)) <= a4^(1/6:E)*δ^(1/6:E)*(a4*(A.denom:E)*δ)^(-(1/4:E)):=by
      have haδ_pos:0 < a4*δ:=by positivity
      have w4:(A.denom:E)<=(a4*δ)⁻¹:=by rw [← one_div,le_div_iff₀ haδ_pos];linarith
      have k2:(A.denom:E)^(1/12:E)<=(a4*δ)^(-(1/12:E)):=by
       have h:=rpl q2.le w4 (by norm_num:(0:E)<=1/12);rwa [Real.inv_rpow haδ_pos.le,← rpow_neg haδ_pos.le] at h
      have o0:(A.denom:E)^(-(1/6:E)) = (A.denom:E)^(-(1/4:E))*(A.denom:E)^(1/12:E):=by rw [← rpa q2];norm_num
      have k0:a4^(1/6:E)*δ^(1/6:E)*(a4*(A.denom:E)*δ)^(-(1/4:E)) = (A.denom:E)^(-(1/4:E))*(a4*δ)^(-(1/12:E)):=by
       have k4:a4*(A.denom:E)*δ=(a4*δ)*(A.denom:E):=by ring
       rw [k4,mul_rpow haδ_pos.le q2.le,← mul_rpow q0.le hδ.le]
       calc
         (a4*δ)^(1/6:E)*((a4*δ)^(-(1/4:E))*(A.denom:E)^(-(1/4:E)))
           = (A.denom:E)^(-(1/4:E))*((a4*δ)^(1/6:E)*(a4*δ)^(-(1/4:E))):=by ring
         _ = (A.denom:E)^(-(1/4:E))*(a4*δ)^(-(1/12:E)):=by rw [← rpa haδ_pos];norm_num
      rw [o0,k0];exact mll k2 (rpow_nonneg q2.le _)
    have z9:8*A.len*(A.denom:E)^(-(1/6:E)) <= 8*a4^(1/6:E)*δ^(1/6:E)*(A.len*(a4*(A.denom:E)*δ)^(-(1/4:E))):=by
      have:=mll o3 (mul_nonneg (by norm_num:(0:E)<=8) q8.le)
      linarith
    have z8:8*a4^(1/6:E)*δ^(1/6:E)*(A.len*(a4*(A.denom:E)*δ)^(-(1/4:E))) <= 8*a4^(1/6:E)*δ^(1/6:E)*((B.hi-A.hi:ℤ):E) := mll j9.le (mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg q0.le _))
       (rpow_nonneg hδ.le _))
    exact e3.trans (z9.trans z8)
   let cardAt:ℕ->E:=fun i =>
    if h:i < m then ((arc (Pseq ⟨i,h⟩).1 (Pseq ⟨i,h⟩).2).pts.card:E) else 0
   let q1:ℕ->ℤ:=fun i =>
    if h:i < m then (arc (Pseq ⟨i,h⟩).1 (Pseq ⟨i,h⟩).2).hi else 0
   have q9:∑ i:Fin m,((arc (Pseq i).1 (Pseq i).2).pts.card:E) = (∑ i∈rg (m-1),cardAt i)+cardAt (m-1):=by
    have h1:∑ i:Fin m,((arc (Pseq i).1 (Pseq i).2).pts.card:E) = ∑ i∈rg m,cardAt i:=by
      have h1a:∑ i:Fin m,((arc (Pseq i).1 (Pseq i).2).pts.card:E) = ∑ i:Fin m,cardAt i.1:=by
       apply sum_congr rfl;intro i _;dsimp only [cardAt];rw [dif_pos i.2]
      rw [h1a];exact Fin.sum_univ_eq_sum_range cardAt m
    rw [h1];have e8:m=(m-1)+1:=by omega
    conv_lhs=>rw [e8,sum_range_succ]
   have k7:(∑ i∈rg (m-1),cardAt i) <= 8*a4^(1/6:E)*(M:E)*δ^(1/6:E):=by
    have v0:∑ i∈rg (m-1),((q1 (i+1)-q1 i:ℤ):E) = ((q1 (m-1)-q1 0:ℤ):E):=by
      have e0:∀ k:ℕ,∑ i∈rg k,((q1 (i+1)-q1 i:ℤ):E) = ((q1 k-q1 0:ℤ):E):=by
       intro k
       induction k with
       | zero=>simp
       | succ k ih =>
         rw [sum_range_succ,ih];push_cast;ring
      exact e0 (m-1)
    have v4:((q1 (m-1)-q1 0:ℤ):E)<=(M:E):=by
      have hm1:m-1 < m:=by omega
      have r7:=(mfc.mp (mf.mp
       ((arc (Pseq ⟨m-1,hm1⟩).1 (Pseq ⟨m-1,hm1⟩).2).hsub
         (Finset.max'_mem _ (arc _ _).nonempty))).1).2
      have r4:=(mfc.mp (mf.mp
       ((arc (Pseq ⟨0,q4⟩).1 (Pseq ⟨0,q4⟩).2).hsub
         (Finset.max'_mem _ (arc _ _).nonempty))).1).1
      have o9:q1 (m-1)=(arc (Pseq ⟨m-1,hm1⟩).1 (Pseq ⟨m-1,hm1⟩).2).hi :=dif_pos hm1;have o7:q1 0=(arc (Pseq ⟨0,q4⟩).1 (Pseq ⟨0,q4⟩).2).hi :=dif_pos q4
      have:q1 (m-1)-q1 0<=(M:ℤ):=by
       rw [o9,o7];dsimp [T5.hi];omega
      exact_mod_cast this
    calc
      ∑ i∈rg (m-1),cardAt i
         <= ∑ i∈rg (m-1),(8*a4^(1/6:E)*δ^(1/6:E)*((q1 (i+1)-q1 i:ℤ):E)):=by
       apply sls;intro i hi;have r6:i < m-1:=mrg.mp hi;have hi1:i < m:=by omega
       have hi2:i+1 < m:=by omega
       simp only [cardAt,q1,hi1,hi2,↓reduceDIte];exact v1 i hi2
      _ = 8*a4^(1/6:E)*δ^(1/6:E) * ∑ i∈rg (m-1),((q1 (i+1)-q1 i:ℤ):E):=by rw [← mul_sum]
      _ = 8*a4^(1/6:E)*δ^(1/6:E)*((q1 (m-1)-q1 0:ℤ):E):=by rw [v0]
      _ <= 8*a4^(1/6:E)*δ^(1/6:E)*(M:E) :=mll v4 (by positivity)
      _ = 8*a4^(1/6:E)*(M:E)*δ^(1/6:E):=by ring
   have w8:∀ (A:T5 f M δ),(A.pts.card:E)<=64*(δ/lam)^(1/4:E):=by
    intro A;have hcA:=A.card_le;have e9:=A.len_le hδ hlam hcd hder_lo;have o2:(1:E)<=(A.denom:E):=by exact_mod_cast A.denom_pos
    have o1:(A.denom:E)^(-(1/6:E))<=1:=by
      rw [rpow_neg (by linarith)];exact inv_le_one_of_one_le₀ (one_le_rpow o2 (by norm_num))
    have q8:0 < A.len:=ltl (by norm_num) A.len_ge_four
    calc
      (A.pts.card:E)<=8*A.len*(A.denom:E)^(-(1/6:E)):=hcA
      _ <= 8*A.len*1:=mll o1 (mul_nonneg (by norm_num) q8.le)
      _ = 8*A.len:=mul_one _
      _ <= 8*(8*(δ/lam)^(1/4:E)):=mll e9 (by norm_num)
      _ = 64*(δ/lam)^(1/4:E):=by ring
   have r5:cardAt (m-1)<=64*(δ/lam)^(1/4:E):=by
    have hm1:m-1 < m:=by omega
    dsimp only [cardAt];rw [dif_pos hm1];exact w8 (arc (Pseq ⟨m-1,hm1⟩).1 (Pseq ⟨m-1,hm1⟩).2)
   rw [u5,q9] at q7;linarith
 have e5:(T0.card:E)<=16*(M:E)*(c*lam)^(1/10:E) + 16*a4^(1/6:E)*(M:E)*δ^(1/6:E)+16:=by
  let t:=T0.card;let emb:=T0.orderEmbOfFin rfl;let sep:E:=min ((c*lam)^(-(1/10:E))) (a4^(-(1/6:E))*δ^(-(1/6:E)))
  have v5:0 < sep:=lt_min (rpow_pos_of_pos (by positivity) _)
   (mul_pos (rpow_pos_of_pos q0 _) (rpow_pos_of_pos hδ _))
  have u6:∀ i:ℕ,(hi:i+16 < t) -> sep<=((emb ⟨i+16,hi⟩-emb ⟨i,by omega⟩:ℤ):E):=by
   intro i hi;let xs4:Fin 4->ℤ:=fun j=>emb ⟨i+j.1,by omega⟩;have w0:StrictMono xs4:=fun a b hab=>emb.strictMono (by show i+a.1 < i+b.1;omega);let ms4:Fin 4->ℤ:=fun j=>round (f (xs4 j:E));let P:=D6 (fun j=>(xs4 j:E)) (fun j=>(ms4 j:E))
   have z7:Function.Injective (fun j=>(xs4 j:E)):=fun a b h =>
    w0.injective (by dsimp only at h;exact_mod_cast h)
   have w2:P.natDegree<=3:=L2 _ _
   have q5:∀ j:Fin 4,P.eval (xs4 j:E)=(ms4 j:E):=fun j =>
    P5 _ _ z7 j
   by_cases hall:∀ j:Fin 17,P.eval (emb ⟨i+j.1,by omega⟩:E) = (round (f (emb ⟨i+j.1,by omega⟩:E)):E)
   ·
    have z5:(Finset.univ.image (fun j:Fin 17=>emb ⟨i+j.1,by omega⟩)) ⊆
       S.filter (fun n=>P.eval (n:E)=(round (f (n:E)):E)):=by
      intro n hn;rcases mim.mp hn with ⟨j,_,rfl⟩
      exact mf.mpr
       ⟨(mf.mp (oem T0 rfl ⟨i+j.1,by omega⟩)).1,hall j⟩
    have z2:17<=(S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card:=by
      have o8:Function.Injective (fun j:Fin 17=>emb ⟨i+j.1,by omega⟩):=by
       intro a b h;have:=emb.injective h;ext;simp at this;omega
      have h17:(Finset.univ.image (fun j:Fin 17=>emb ⟨i+j.1,by omega⟩)).card=17:=by rw [cii _ o8,Finset.card_fin]
      calc
       17=(Finset.univ.image (fun j:Fin 17=>emb ⟨i+j.1,by omega⟩)).card:=h17.symm
       _ <= (S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card :=clc z5
    obtain ⟨hhas,hq_le⟩:=L5 w2 xs4 ms4 w0 q5
    have w6:P ∉ goodPolys:=by
      intro hPin
      have z3:=(mf.mp (oem T0 rfl ⟨i,by omega⟩)).2;exact z3 ⟨P,hPin,by simpa [xs4,ms4] using q5 0⟩
    have r3:1 < a4*(D5 P:E)*δ:=by
      by_contra hle
      push Not at hle
      exact w6 (mf.mpr ⟨w7 P w2 (by omega),w2,z2,hhas,hle⟩)
    have v3:((xs4 3-xs4 0:ℤ):E)<=((emb ⟨i+16,hi⟩-emb ⟨i,by omega⟩:ℤ):E):=by
      have h1:xs4 3<=emb ⟨i+16,hi⟩:=emb.monotone (by show i+3<=i+16;omega);have h2:xs4 0=emb ⟨i,by omega⟩:=rfl;exact_mod_cast sub_le_sub_right h1 _
    have o4:(0:E)<=((emb ⟨i+16,hi⟩-emb ⟨i,by omega⟩:ℤ):E):=by
      have:emb ⟨i,by omega⟩ < emb ⟨i+16,hi⟩:=emb.strictMono (by show i < i+16;omega)
      exact_mod_cast (sub_pos.mpr this).le
    have o5:(0:E)<=((xs4 3-xs4 0:ℤ):E):=by
      have:xs4 0 < xs4 3:=w0 (by decide:(0:Fin 4) < 3)
      exact_mod_cast (sub_pos.mpr this).le
    have z0:(a4*δ)⁻¹<=((emb ⟨i+16,hi⟩-emb ⟨i,by omega⟩:ℤ):E)^6:=by
      have h1:(a4*δ)⁻¹ < (D5 P:E):=by rw [inv_lt_iff_one_lt_mul₀' (by positivity)];linarith
      have h2:((xs4 3-xs4 0:ℤ):E)^6<=((emb ⟨i+16,hi⟩-emb ⟨i,by omega⟩:ℤ):E)^6 :=pow_le_pow_left₀ o5 v3 6;linarith
    have hrp:=rpl (by positivity) z0 (by norm_num:(0:E)<=1/6);rw [Real.inv_rpow (by positivity),mul_rpow q0.le hδ.le,mul_inv,← rpow_neg q0.le,← rpow_neg hδ.le,← rpn _ 6,← rpm o4] at hrp;norm_num at hrp;push_cast
    exact (min_le_right _ _).trans hrp
   ·
    push Not at hall
    obtain ⟨j0,hj0_ne⟩:=hall
    have j6:4<=j0.1:=by
      by_contra hlt
      have:=q5 ⟨j0.1,by omega⟩
      exact hj0_ne (by simpa [xs4,ms4] using this)
    let xs5:Fin 5->ℤ:=fun k =>
      if hk:k.1 < 4 then emb ⟨i+k.1,by omega⟩ else emb ⟨i+j0.1,by omega⟩
    have v8:StrictMono xs5:=by
      intro a b hab
      by_cases ha:a.1 < 4 <;> by_cases hb:b.1 < 4
      · simp only [xs5,ha,hb,↓reduceDIte];exact emb.strictMono (by show i+a.1 < i+b.1;omega)
      · simp only [xs5,ha,hb,↓reduceDIte];exact emb.strictMono (by show i+a.1 < i+j0.1;omega)
      · omega
      · omega
    have e7:∀ k:Fin 5,xs5 k∈D9 f M δ:=by
      intro k
      by_cases hk:k.1 < 4
      ·
       simp only [xs5,hk,↓reduceDIte];exact (mf.mp (oem T0 rfl ⟨i+k.1,by omega⟩)).1
      ·
       simp only [xs5,hk,↓reduceDIte];exact (mf.mp (oem T0 rfl ⟨i+j0.1,by omega⟩)).1
    have w5:T9 (fun k=>(xs5 k:E)) (fun k=>(round (f (xs5 k:E)):E))≠0:=by
      intro hdd0;let Q:=D6 (fun k=>(xs5 k:E)) (fun k=>(round (f (xs5 k:E)):E))
      have z6:Function.Injective (fun k=>(xs5 k:E)):=fun a b h =>
       v8.injective (by dsimp only at h;exact_mod_cast h)
      have j8:Q.natDegree<=4:=L2 _ _;have j2:Q.coeff 4=0:=by rw [S9 _ _];exact hdd0
      have z4:Q.natDegree<=3:=by
       by_contra hgt
       have j4:Q.natDegree=4:=by omega
       have hlc:Q.leadingCoeff=0:=by rw [Polynomial.leadingCoeff,j4];exact j2
       have hQ0:Q=0:=Polynomial.leadingCoeff_eq_zero.mp hlc;rw [hQ0,Polynomial.natDegree_zero] at j4;omega
      have u3:∀ j:Fin 4,Q.eval (xs4 j:E)=(ms4 j:E):=by
       intro j
       have h:=P5 (fun k=>(xs5 k:E)) (fun k=>(round (f (xs5 k:E)):E))
         z6 ⟨j.1,by omega⟩
       simpa [Q,xs5,xs4,ms4,j.2] using h
      have hQP:Q=P:=Q2 _ _ z7 Q z4 u3
      have hQ4:=P5 (fun k=>(xs5 k:E)) (fun k=>(round (f (xs5 k:E)):E))
       z6 ⟨4,by omega⟩
      change Q.eval (xs5 ⟨4,by omega⟩:E)=(round (f (xs5 ⟨4,by omega⟩:E)):E) at hQ4;rw [hQP] at hQ4;exact hj0_ne (by simpa [xs5] using hQ4)
    have o6:=C3 hδ hlam hc hcd hder_hi xs5 v8 e7 w5
    have v2:((xs5 4-xs5 0:ℤ):E)<=((emb ⟨i+16,hi⟩-emb ⟨i,by omega⟩:ℤ):E):=by
      have h1:xs5 4<=emb ⟨i+16,hi⟩:=by
       dsimp only [xs5];rw [dif_neg (by norm_num)];exact emb.monotone (by show i+j0.1<=i+16;omega)
      have h2:xs5 0=emb ⟨i,by omega⟩:=by simp [xs5]
      rw [h2];exact_mod_cast sub_le_sub_right h1 _
    have u1:a4^(-(1/6:E))*δ^(-(1/6:E))<=δ^(-(1/6:E))/2:=by
      have e4:(64:E)<=a4:=by dsimp [a4];linarith
      have hrp:=rpl (by norm_num) e4 (by norm_num:(0:E)<=1/6)
      have h64:(64:E)^(1/6:E)=2:=by
       have:(64:E)=(2:E)^(6:E):=by norm_num
       rw [this,← rpm (by norm_num)];norm_num
      rw [h64] at hrp
      have j1:a4^(-(1/6:E))<=1/2:=by
       rw [rpow_neg q0.le,one_div];simpa [one_div] using inv_anti₀ (by norm_num) hrp
      have hδp:0<=δ^(-(1/6:E)):=rpow_nonneg hδ.le _;nlinarith
    have u7:sep<=min ((c*lam)^(-(1/10:E))) (δ^(-(1/6:E))/2) :=le_min (min_le_left _ _) ((min_le_right _ _).trans u1);exact u7.trans (o6.trans v2)
  by_cases ht0:t=0
  · rw [show T0.card=0 from ht0,Nat.cast_zero];positivity
  ·
   let q16:ℕ:=(t-1)/16;let embAt:ℕ->ℤ:=fun j=>if hj:j < t then emb ⟨j,hj⟩ else 0
   have v7:(q16:E)*sep<=(M:E):=by
    have v0:∑ j∈rg q16,((embAt (16*(j+1))-embAt (16*j):ℤ):E) = ((embAt (16*q16)-embAt 0:ℤ):E):=by
      have e0:∀ k:ℕ,∑ j∈rg k,((embAt (16*(j+1))-embAt (16*j):ℤ):E) = ((embAt (16*k)-embAt 0:ℤ):E):=by
       intro k
       induction k with
       | zero=>simp
       | succ k ih =>
         rw [sum_range_succ,ih];push_cast;ring
      exact e0 q16
    have v4:((embAt (16*q16)-embAt 0:ℤ):E)<=(M:E):=by
      have v6:16*q16 < t:=by dsimp [q16,t];omega
      have u4:0 < t:=by omega
      have hhi:=(mfc.mp (mf.mp
       (mf.mp (oem T0 rfl ⟨16*q16,v6⟩)).1).1).2
      have hlo:=(mfc.mp (mf.mp
       (mf.mp (oem T0 rfl ⟨0,u4⟩)).1).1).1
      have h1:embAt (16*q16)=emb ⟨16*q16,v6⟩:=dif_pos v6;have h2:embAt 0=emb ⟨0,u4⟩:=dif_pos u4;have hle:embAt (16*q16)-embAt 0<=(M:ℤ):=by rw [h1,h2];dsimp [emb];omega
      exact_mod_cast hle
    calc
      (q16:E)*sep=∑ _j∈rg q16,sep:=by simp
      _ <= ∑ j∈rg q16,((embAt (16*(j+1))-embAt (16*j):ℤ):E):=by
       apply sls;intro j hj;have hj':=mrg.mp hj;have h1:16*j+16 < t:=by dsimp [q16,t] at hj' ⊢;omega
       have h2:16*j < t:=by omega
       have h3:16*(j+1)=16*j+16:=by ring
       have v1:=u6 (16*j) h1;have he1:embAt (16*(j+1))=emb ⟨16*j+16,h1⟩:=by rw [h3];exact dif_pos h1
       have he2:embAt (16*j)=emb ⟨16*j,h2⟩:=dif_pos h2;rw [he1,he2];exact v1
      _ = ((embAt (16*q16)-embAt 0:ℤ):E):=v0
      _ <= (M:E):=v4
   have j5:(q16:E)<=(M:E)*(c*lam)^(1/10:E) + a4^(1/6:E)*(M:E)*δ^(1/6:E):=by
    have j1:sep⁻¹<=(c*lam)^(1/10:E)+a4^(1/6:E)*δ^(1/6:E):=by
      rcases min_cases ((c*lam)^(-(1/10:E))) (a4^(-(1/6:E))*δ^(-(1/6:E))) with
       ⟨hmin,_⟩ | ⟨hmin,_⟩
      ·
       rw [show sep=(c*lam)^(-(1/10:E)) from hmin,rpow_neg (by positivity),inv_inv];linarith [mul_nonneg (rpow_nonneg q0.le (1/6:E)) (rpow_nonneg hδ.le (1/6:E))]
      ·
       rw [show sep=a4^(-(1/6:E))*δ^(-(1/6:E)) from hmin,mul_inv,rpow_neg q0.le,rpow_neg hδ.le,inv_inv,inv_inv];linarith [rpow_nonneg (by positivity:(0:E)<=c*lam) (1/10:E)]
    have h1:(q16:E)<=(M:E)*sep⁻¹:=by rw [← div_eq_mul_inv,le_div_iff₀ v5];exact v7
    have h2:(M:E)*sep⁻¹<=(M:E)*((c*lam)^(1/10:E)+a4^(1/6:E)*δ^(1/6:E)) :=mll j1 (ncn M);linarith
   have r2:(T0.card:E)<=16*(q16:E)+16:=by
    have:t<=16*q16+16:=by dsimp [q16,t];omega
    exact_mod_cast this
   linarith
 have j7:(S.card:E)=(S0.card:E)+(T0.card:E):=by exact_mod_cast u2
 have w3:(0:E)<=(M:E):=ncn M;have hδ16_nn:0<=δ^(1/6:E):=rpow_nonneg hδ.le _;have w9:0<=lam^(1/10:E):=rpow_nonneg hlam.le _;have e2:0<=(δ/lam)^(1/4:E):=rpow_nonneg (by positivity) _
 have ht1:16*(M:E)*(c*lam)^(1/10:E)<=16*c*((M:E)*lam^(1/10:E)):=by
  have:=mll v9 (mul_nonneg (by norm_num:(0:E)<=16) w3)
  linarith
 have ht2:48*a4^(1/6:E)*(M:E)*δ^(1/6:E) <= 1536*c*((M:E)*δ^(1/6:E)):=by
  have:=mlr u0 (mul_nonneg w3 hδ16_nn)
  linarith
 have r1:(S.card:E)<=16*c*((M:E)*lam^(1/10:E)) + 1536*c*((M:E)*δ^(1/6:E))+256*(δ/lam)^(1/4:E)+16:=by linarith
 have w1:0<=c:=by linarith
 nlinarith [mul_nonneg w1 (mul_nonneg w3 w9),mul_nonneg w1 (mul_nonneg w3 hδ16_nn),mul_nonneg w1 e2]
theorem M3 {v D H:ℕ} (hv:1<=v) (hD:1<=D) (hH:1<=H)
  (hH_le:4*H<=D^2) :
  (((Finset.Icc (D:ℤ) (2*(D:ℤ))).filter (fun (d:ℤ) =>
    ∃ m:ℤ,|((v:E)-(m:E)*(d:E)^2)| < (H:E))).card:E) <=
   3*10^5 * ((v:E)^(1/10:E)*(D:E)^(2/5:E) + (D:E)^(2/3:E)*(H:E)^(1/6:E) + (H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E)+1):=by
 classical
 let f:E->E:=fun u=>(v:E)/u^2;let δ:E:=(H:E)/(D:E)^2;let lam:E:=120*(v:E)/(2*(D:E))^6;let c:E:=64;have hvR:(0:E) < (v:E):=by exact_mod_cast hv
 have hDR:(0:E) < (D:E):=by exact_mod_cast hD
 have hHR:(0:E) < (H:E):=by exact_mod_cast hH
 have hδ:0 < δ:=by positivity
 have hδ_le:δ<=1/4:=by
  dsimp [δ];rw [div_le_div_iff₀ (sq_pos_of_pos hDR) (by norm_num)]
  have:4*(H:E)<=(D:E)^2:=by exact_mod_cast hH_le
  linarith
 have w5:0 < lam:=by positivity
 have hcd:∀ t∈Icc (D:E) (2*(D:E)),ContDiffAt E 4 f t:=by
  intro t ht;have w0:t≠0:=by linarith [ht.1]
  exact K1 (v:E) 2 4 w0
 have q7:∀ t∈Icc (D:E) (2*(D:E)),lam <= |iteratedDeriv 4 f t|:=by
  intro t ht;have q0:0 < t:=ltl hDR ht.1;rw [G0 (v:E) q0,aop (by positivity)];dsimp [lam];exact dll (by positivity) (pow_pos q0 6) (pow_le_pow_left₀ q0.le ht.2 6)
 have q8:∀ t∈Icc (D:E) (2*(D:E)),|iteratedDeriv 4 f t| <= c*lam:=by
  intro t ht;have q0:0 < t:=ltl hDR ht.1;rw [G0 (v:E) q0,aop (by positivity)];have hcl:c*lam=120*(v:E)/(D:E)^6:=by dsimp [c,lam];field_simp [hDR.ne'];ring
  rw [hcl];exact dll (by positivity) (pow_pos hDR 6) (pow_le_pow_left₀ hDR.le ht.1 6)
 have hsub:(Finset.Icc (D:ℤ) (2*(D:ℤ))).filter (fun (d:ℤ) =>
    ∃ m:ℤ,|((v:E)-(m:E)*(d:E)^2)| < (H:E))⊆D9 f D δ:=by
  intro d hd;rcases mf.mp hd with ⟨hd_icc,m,hm⟩;refine mf.mpr ⟨hd_icc,?_⟩;have q9:(D:E)<=(d:E):=by exact_mod_cast (mfc.mp hd_icc).1
  have q1:(0:E) < (d:E):=ltl hDR q9
  have w1:|f (d:E)-(m:E)| < δ:=by
   have heq:f (d:E)-(m:E)=((v:E)-(m:E)*(d:E)^2)/(d:E)^2:=by dsimp [f];field_simp [q1.ne']
   rw [heq,abs_div,aop (sq_pos_of_pos q1)]
   calc
    |((v:E)-(m:E)*(d:E)^2)| / (d:E)^2
       < (H:E)/(d:E)^2:=div_lt_div_of_pos_right hm (sq_pos_of_pos q1)
    _ <= (H:E)/(D:E)^2:=dll hHR.le (sq_pos_of_pos hDR)
       (pow_le_pow_left₀ hDR.le q9 2)
  have hrm:round (f (d:E))=m:=K4 (ltl w1 (by linarith));rwa [hrm]
 have q5:(((Finset.Icc (D:ℤ) (2*(D:ℤ))).filter (fun (d:ℤ) =>
    ∃ m:ℤ,|((v:E)-(m:E)*(d:E)^2)| < (H:E))).card:E) <=
   ((D9 f D δ).card:E):=by exact_mod_cast clc hsub
 have hHS:=C4 hD hδ hδ_le w5 (by norm_num:(1:E)<=c) hcd q7 q8
 have ht1:(D:E)*lam^(1/10:E)<=2*(v:E)^(1/10:E)*(D:E)^(2/5:E):=by
  have q6:lam=(120/64:E)*((v:E)/(D:E)^6):=by dsimp [lam];ring
  rw [q6,mul_rpow (by positivity) (by positivity),div_rpow hvR.le (by positivity),← rpn (D:E) 6,← rpm hDR.le]
  have q2:(120/64:E)^(1/10:E)<=2:=by
   calc
    (120/64:E)^(1/10:E)<=(2:E)^(1/10:E) :=rpl (by norm_num) (by norm_num) (by norm_num)
    _ <= (2:E)^(1:E):=rpe (by norm_num) (by norm_num)
    _ = 2:=rpow_one 2
  have w2:(D:E)*((v:E)^(1/10:E)/(D:E)^((6:E)*(1/10:E))) = (v:E)^(1/10:E)*(D:E)^(2/5:E):=by
   have h1:(D:E)/(D:E)^((6:E)*(1/10:E))=(D:E)^(2/5:E):=by
    rw [div_eq_mul_inv,← rpow_neg hDR.le]
    conv_lhs=>arg 1;rw [← rpow_one (D:E)]
    rw [← rpa hDR];norm_num
   calc
    (D:E)*((v:E)^(1/10:E)/(D:E)^((6:E)*(1/10:E)))
       = (v:E)^(1/10:E)*((D:E)/(D:E)^((6:E)*(1/10:E))):=by ring
    _ = (v:E)^(1/10:E)*(D:E)^(2/5:E):=by rw [h1]
  calc
   (D:E)*((120/64:E)^(1/10:E)*((v:E)^(1/10:E)/(D:E)^((6:E)*(1/10:E))))
      = (120/64:E)^(1/10:E)*((D:E)*((v:E)^(1/10:E)/(D:E)^((6:E)*(1/10:E)))):=by ring
   _ = (120/64:E)^(1/10:E)*((v:E)^(1/10:E)*(D:E)^(2/5:E)):=by rw [w2]
   _ <= 2*((v:E)^(1/10:E)*(D:E)^(2/5:E)) :=mlr q2 (by positivity)
   _ = 2*(v:E)^(1/10:E)*(D:E)^(2/5:E):=by ring
 have ht2:(D:E)*δ^(1/6:E)=(D:E)^(2/3:E)*(H:E)^(1/6:E):=by
  dsimp [δ];rw [div_rpow hHR.le (by positivity),← rpn (D:E) 2,← rpm hDR.le]
  have h1:(D:E)/(D:E)^((2:E)*(1/6:E))=(D:E)^(2/3:E):=by
   rw [div_eq_mul_inv,← rpow_neg hDR.le]
   conv_lhs=>arg 1;rw [← rpow_one (D:E)]
   rw [← rpa hDR];norm_num
  calc
   (D:E)*((H:E)^(1/6:E)/(D:E)^((2:E)*(1/6:E)))
      = ((D:E)/(D:E)^((2:E)*(1/6:E)))*(H:E)^(1/6:E):=by ring
   _ = (D:E)^(2/3:E)*(H:E)^(1/6:E):=by rw [h1]
 have ht3:(δ/lam)^(1/4:E)<=(H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E):=by
  have hdl:δ/lam=(64/120:E)*((H:E)*(D:E)^4/(v:E)):=by dsimp [δ,lam];field_simp [hDR.ne',hvR.ne'];ring
  rw [hdl,mul_rpow (by positivity) (by positivity),div_rpow (by positivity) hvR.le,mul_rpow hHR.le (by positivity),← rpn (D:E) 4,← rpm hDR.le];norm_num
  have q2:(8/15:E)^(1/4:E)<=1:=by
   calc
    (8/15:E)^(1/4:E)<=(1:E)^(1/4:E) :=rpl (by norm_num) (by norm_num) (by norm_num)
    _ = 1:=Real.one_rpow _
  have q4:0<=(H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E):=by positivity
  calc
   (8/15:E)^(1/4:E)*((H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E))
      <= 1*((H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E)) :=
    mlr q2 q4
   _ = (H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E):=one_mul _
 have q3:2000*c*((D:E)*lam^(1/10:E)+(D:E)*δ^(1/6:E) + (δ/lam)^(1/4:E)+1) <= 3*10^5*((v:E)^(1/10:E)*(D:E)^(2/5:E) + (D:E)^(2/3:E)*(H:E)^(1/6:E) + (H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E)+1):=by
  have w4:0<=(v:E)^(1/10:E)*(D:E)^(2/5:E):=by positivity
  have w6:0<=(D:E)^(2/3:E)*(H:E)^(1/6:E):=by positivity
  have w3:0<=(H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E):=by positivity
  dsimp [c];linarith
 exact q5.trans (hHS.trans q3)
end
lemma M2 (S:Finset ℕ) (hS:∀ p∈S,Nat.Prime p) :
  ∑ p∈S,(1:E)/(p:E)^2 < 1/2:=by
 let S_small:=S.filter (fun p=>p<=7);let S_big:=S.filter (fun p=>7 < p)
 have q7:∑ p∈S,(1:E)/(p:E)^2 = (∑ p∈S_small,(1:E)/(p:E)^2)+(∑ p∈S_big,(1:E)/(p:E)^2):=by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p=>p<=7)];congr 1;apply sum_congr _ (fun _ _=>rfl);ext p;simp [S_big]
 have q1:S_small⊆({2,3,5,7}:Finset ℕ):=by
  intro p hp;have hfl:=mf.mp hp;have hpr:=hS p hfl.1;have hle:=hfl.2
  interval_cases p <;> first | decide | (exfalso;revert hpr;decide)
 have q4:∑ p∈S_small,(1:E)/(p:E)^2 <= 1/4+1/9+1/25+1/49:=by
  calc
   ∑ p∈S_small,(1:E)/(p:E)^2
     <= ∑ p∈({2,3,5,7}:Finset ℕ),(1:E)/(p:E)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg q1 (fun _ _ _=>by positivity)
   _ = 1/4+1/9+1/25+1/49:=by norm_num
 have q6:∑ p∈S_big,(1:E)/(p:E)^2<=1/14:=by
  by_cases hne:S_big.Nonempty
  ·
   let N:=S_big.max' hne;let odds:Finset ℕ:=(Finset.Icc 4 (N/2)).image (fun k=>2*k+1)
   have q3:S_big⊆odds:=by
    intro p hp;have hfl:=mf.mp hp;have hpr:=hS p hfl.1
    have w4:p % 2=1:=by
     rcases hpr.eq_two_or_odd with rfl | h
     · omega
     · exact h
    have w5:p<=N:=le_max' S_big p hp;refine mim.mpr ⟨p/2,mfc.mpr ⟨by omega,by omega⟩,by omega⟩
   have w3:∑ p∈S_big,(1:E)/(p:E)^2<=∑ p∈odds,(1:E)/(p:E)^2 :=Finset.sum_le_sum_of_subset_of_nonneg q3 (fun _ _ _=>by positivity);have q9:Function.Injective (fun k:ℕ=>2*k+1):=fun a b h=>by dsimp only at h;omega
   have w2:∑ p∈odds,(1:E)/(p:E)^2 = ∑ k∈Finset.Icc 4 (N/2),(1:E)/((2*k+1:ℕ):E)^2 :=Finset.sum_image (fun a _ b _ h=>q9 h)
   have q0:∀ k∈Finset.Icc 4 (N/2),(1:E)/((2*k+1:ℕ):E)^2 <= (1/2:E)*(1/(2*(k:E)-1)-1/(2*(k:E)+1)):=by
    intro k hk;have hk4:(4:E)<=(k:E):=by exact_mod_cast (mfc.mp hk).1
    have h1:(0:E) < 2*(k:E)-1:=by linarith
    have h2:(0:E) < 2*(k:E)+1:=by linarith
    have q8:(1/2:E)*(1/(2*(k:E)-1)-1/(2*(k:E)+1)) = 1/((2*(k:E)-1)*(2*(k:E)+1)):=by field_simp [h1.ne',h2.ne'];ring
    rw [q8];push_cast;exact dll (by norm_num) (by positivity) (by nlinarith)
   have q2:∀ m:ℕ,4<=m -> ∑ k∈Finset.Icc 4 m,(1/2:E)*(1/(2*(k:E)-1)-1/(2*(k:E)+1)) = (1/2:E)*(1/7-1/(2*(m:E)+1)):=by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base=>norm_num
    | succ n hn ih =>
     have w0:Finset.Icc 4 (n+1)=insert (n+1) (Finset.Icc 4 n):=by ext x;simp only [mfc,Finset.mem_insert];omega
     rw [w0,Finset.sum_insert (by simp),ih];push_cast;ring
   have hN4:4<=N/2:=by
    rcases hne with ⟨p,hp⟩;have hle:=le_max' S_big p hp;have hgt:=(mf.mp hp).2;omega
   have w1:∑ k∈Finset.Icc 4 (N/2),(1:E)/((2*k+1:ℕ):E)^2 <= (1/2:E)*(1/7-1/(2*((N/2:ℕ):E)+1)):=by
    calc
     _ <= ∑ k∈Finset.Icc 4 (N/2),(1/2:E)*(1/(2*(k:E)-1)-1/(2*(k:E)+1)) :=sls q0
     _ = (1/2:E)*(1/7-1/(2*((N/2:ℕ):E)+1)):=q2 (N/2) hN4
   have q5:(0:E)<=1/(2*((N/2:ℕ):E)+1):=by positivity
   linarith
  ·
   rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty];norm_num
 linarith
lemma S6 (v H d:ℕ) (hd:0 < d) :
  (((Finset.Ioo 0 H).filter (fun j=>d∣v+j)).card:E)<=(H:E)/(d:E)+1:=by
 let S:=(Finset.Ioo 0 H).filter (fun j=>d∣v+j)
 by_cases hne:S.Nonempty
 ·
  let j0:=S.min' hne;have q1:j0∈S:=Finset.min'_mem S hne;have q0:d∣v+j0:=(mf.mp q1).2;let f:ℕ->ℕ:=fun j=>(j-j0)/d
  have q3:Set.InjOn f S:=by
   intro a ha b hb heq;have q9:j0<=a:=min'_le S a ha;have q8:j0<=b:=min'_le S b hb
   have q5:d∣a-j0:=by
    have h1:d∣v+a:=(mf.mp ha).2
    have:v+a=(v+j0)+(a-j0):=by omega
    exact (Nat.dvd_add_right q0).mp (this ▸ h1)
   have q4:d∣b-j0:=by
    have h1:d∣v+b:=(mf.mp hb).2
    have:v+b=(v+j0)+(b-j0):=by omega
    exact (Nat.dvd_add_right q0).mp (this ▸ h1)
   have h1:d*f a=a-j0:=Nat.mul_div_cancel' q5;have h2:d*f b=b-j0:=Nat.mul_div_cancel' q4;rw [heq] at h1;omega
  have q2:S.image f⊆rg (H/d+1):=by
   intro y hy;rcases mim.mp hy with ⟨j,hj,rfl⟩;have q6:j < H:=(mfi.mp (mf.mp hj).1).2;rw [mrg]
   have:(j-j0)/d<=H/d:=Nat.div_le_div_right (by omega)
   dsimp [f];omega
  have hcard:S.card<=H/d+1:=by
   calc
    S.card=(S.image f).card:=(Finset.card_image_iff.mpr q3).symm
    _ <= (rg (H/d+1)).card:=clc q2
    _ = H/d+1:=card_range _
  have hdR:(0:E) < (d:E):=by exact_mod_cast hd
  have w0:((H/d:ℕ):E)<=(H:E)/(d:E):=by
   rw [le_div_iff₀ hdR];exact_mod_cast Nat.div_mul_le_self H d
  have q7:(S.card:E)<=((H/d:ℕ):E)+1:=by exact_mod_cast hcard
  linarith
 ·
  change (S.card:E)<=(H:E)/(d:E)+1;rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty,Nat.cast_zero];positivity
lemma Q5 (v H:ℕ) (hH:16<=H) :
  (((Finset.Ioo 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j)).card:E) <
   (3/4:E)*(H:E):=by
 let P:=(rg (H/4)).filter Nat.Prime
 have hsub:(Finset.Ioo 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j) ⊆
   P.biUnion (fun p=>(Finset.Ioo 0 H).filter (fun j=>p^2∣v+j)):=by
  intro j hj;rcases mf.mp hj with ⟨hjIoo,p,hp_lt,hp_pr,hp_dvd⟩;exact mbu.mpr ⟨p,mf.mpr ⟨mrg.mpr hp_lt,hp_pr⟩,mf.mpr ⟨hjIoo,hp_dvd⟩⟩
 have h1:(((Finset.Ioo 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j)).card:E) <= ∑ p∈P,(((Finset.Ioo 0 H).filter (fun j=>p^2∣v+j)).card:E):=by
  have q2:=(clc hsub).trans card_biUnion_le;exact_mod_cast q2
 have h2:∑ p∈P,(((Finset.Ioo 0 H).filter (fun j=>p^2∣v+j)).card:E) <= ∑ p∈P,((H:E)/(p:E)^2+1):=by
  apply sls;intro p hp;have q1:0 < p^2:=pow_pos (mf.mp hp).2.pos 2;have h:=S6 v H (p^2) q1;simpa [Nat.cast_pow] using h
 have h3:∑ p∈P,((H:E)/(p:E)^2+1) = (H:E)*(∑ p∈P,(1:E)/(p:E)^2)+(P.card:E):=by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,mul_sum];congr 1;apply sum_congr rfl;intro p _;ring
 have q0:∑ p∈P,(1:E)/(p:E)^2 < 1/2 :=M2 P (fun p hp=>(mf.mp hp).2)
 have q4:(P.card:E)<=(H:E)/4:=by
  have q2:P.card<=H/4:=by
   calc
    P.card<=(rg (H/4)).card:=card_filter_le _ _
    _ = H/4:=card_range _
  have q5:((H/4:ℕ):E)<=(H:E)/4:=by
   rw [le_div_iff₀ (by norm_num:(0:E) < 4)];exact_mod_cast Nat.div_mul_le_self H 4
  exact (by exact_mod_cast q2:(P.card:E)<=((H/4:ℕ):E)).trans q5
 have q3:(0:E) < (H:E):=by exact_mod_cast (show 0 < H by omega)
 have q6:(H:E)*(∑ p∈P,(1:E)/(p:E)^2) < (H:E)*(1/2) :=mul_lt_mul_of_pos_left q0 q3;linarith
lemma K2 (v H:ℕ) (hH:16<=H) (hvH:v+H<=(H/4)^2) :
  ∃ j∈Finset.Ioo 0 H,Squarefree (v+j):=by
 by_contra hnone
 push Not at hnone
 have q2:Finset.Ioo 0 H ⊆
   (Finset.Ioo 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j):=by
  intro j hj;refine mf.mpr ⟨hj,?_⟩;have q6:0 < j:=(mfi.mp hj).1;have q8:j < H:=(mfi.mp hj).2;have q1:=hnone j hj;rw [Nat.squarefree_iff_prime_squarefree] at q1
  push Not at q1
  obtain ⟨p,hp_pr,hp_dvd⟩:=q1;have q0:p^2∣v+j:=by simpa [sq] using hp_dvd
  have q7:p^2<=v+j:=Nat.le_of_dvd (by omega) q0
  have q4:p < H/4:=by
   by_contra hge
   have:(H/4)^2<=p^2:=Nat.pow_le_pow_left (by omega) 2
   omega
  exact ⟨p,q4,hp_pr,q0⟩
 have q5:((Finset.Ioo 0 H).card:E) <= (((Finset.Ioo 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j)).card:E):=by exact_mod_cast clc q2
 have q3:((Finset.Ioo 0 H).card:E)=(H:E)-1:=by
  rw [Nat.card_Ioo,Nat.sub_zero]
  have:(1:ℕ)<=H:=by omega
  rw [Nat.cast_sub this,Nat.cast_one]
 have hlt:=Q5 v H hH;have hHR:(16:E)<=(H:E):=by exact_mod_cast hH
 linarith
def T3 (v H D:ℕ):Finset ℕ :=(Finset.Ico D (2*D)).filter (fun p=>Nat.Prime p/\∃ j∈Finset.Ioo 0 H,p^2∣v+j)
lemma G3 (v H D:ℕ) (hDH:H<=D^2) :
  ((Finset.Ioo 0 H).filter (fun j=>∃ p∈Finset.Ico D (2*D),Nat.Prime p/\p^2∣v+j)).card <= (T3 v H D).card:=by
 classical
 let J:=(Finset.Ioo 0 H).filter (fun j=>∃ p∈Finset.Ico D (2*D),Nat.Prime p/\p^2∣v+j)
 have hex:∀ j∈J,∃ p∈T3 v H D,p^2∣v+j:=by
  intro j hj;rcases mf.mp hj with ⟨hjIoo,p,hpIco,hpPr,hpDvd⟩;exact ⟨p,mf.mpr ⟨hpIco,hpPr,j,hjIoo,hpDvd⟩,hpDvd⟩
 let g:ℕ->ℕ:=fun j=>if h:j∈J then Classical.choose (hex j h) else 0
 have q0:∀ j∈J,g j∈T3 v H D:=by
  intro j hj;simp only [g,hj,↓reduceDIte];exact (Classical.choose_spec (hex j hj)).1
 have q1:∀ j∈J,(g j)^2∣v+j:=by
  intro j hj;simp only [g,hj,↓reduceDIte];exact (Classical.choose_spec (hex j hj)).2
 have q5:Set.InjOn g J:=by
  intro a ha b hb heq;set p:=g a;have q4:p∈T3 v H D:=q0 a ha;have q7:D<=p:=(mfo.mp (mf.mp q4).1).1;have q6:H<=p^2:=hDH.trans (Nat.pow_le_pow_left q7 2);have q3:p^2∣v+a:=q1 a ha
  have q2:p^2∣v+b:=heq ▸ q1 b hb;have q9:=mfi.mp (mf.mp ha).1;have q8:=mfi.mp (mf.mp hb).1;rcases le_total a b with hab | hba
  ·
   have hsub:p^2∣b-a:=by
    have:v+b=(v+a)+(b-a):=by omega
    exact (Nat.dvd_add_right q3).mp (this ▸ q2)
   have hlt:b-a < p^2:=by omega
   have h0:b-a=0:=by
    by_contra hne
    exact not_le_of_gt hlt (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hsub)
   omega
  ·
   have hsub:p^2∣a-b:=by
    have:v+a=(v+b)+(a-b):=by omega
    exact (Nat.dvd_add_right q2).mp (this ▸ q3)
   have hlt:a-b < p^2:=by omega
   have h0:a-b=0:=by
    by_contra hne
    exact not_le_of_gt hlt (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hsub)
   omega
 calc
  J.card=(J.image g).card:=(Finset.card_image_iff.mpr q5).symm
  _ <= (T3 v H D).card:=clc (Finset.image_subset_iff.mpr q0)
lemma S3 {v H D:ℕ} (hv:1<=v) (hD:1<=D) (hH:1<=H)
  (hH_le:4*H<=D^2) :
  ((T3 v H D).card:E) <= 3*10^5 * ((v:E)^(1/10:E)*(D:E)^(2/5:E) + (D:E)^(2/3:E)*(H:E)^(1/6:E) + (H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E)+1):=by
 classical
 let target:=(Finset.Icc (D:ℤ) (2*(D:ℤ))).filter (fun (d:ℤ) =>
  ∃ m:ℤ,|((v:E)-(m:E)*(d:E)^2)| < (H:E))
 have hsub:(T3 v H D).image (fun p:ℕ=>(p:ℤ))⊆target:=by
  intro d hd;rcases mim.mp hd with ⟨p,hp,rfl⟩;rcases mf.mp hp with ⟨hpIco,_,j,hjIoo,m,hm⟩;have q1:=mfo.mp hpIco;have q0:=mfi.mp hjIoo
  refine mf.mpr ⟨mfc.mpr ⟨by omega,by omega⟩,(m:ℤ),?_⟩
  have heq:(v:E)-(m:E)*(p:E)^2=-(j:E):=by
   have:(v:E)+(j:E)=(p:E)^2*(m:E):=by exact_mod_cast hm
   linarith
  push_cast;rw [heq,abs_neg,aop (by exact_mod_cast q0.1)];exact_mod_cast q0.2
 have hcard:((T3 v H D).card:E)<=(target.card:E):=by
  have h1:(T3 v H D).card=((T3 v H D).image (fun p:ℕ=>(p:ℤ))).card :=(cii _ Nat.cast_injective).symm;exact_mod_cast h1 ▸ clc hsub
 exact hcard.trans (M3 hv hD hH hH_le)
lemma K0 (p a:E) (hp:p≠0) (hpa:p+a≠0) :
  -(2*p-a)/p^2+(2*p+3*a)/(p+a)^2=a^3/(p^2*(p+a)^2):=by
 field_simp [hp,hpa];ring
lemma M5 {v H D:ℕ} (hv:1<=v) (hD:1<=D) (hH:1<=H)
  (hHD:14*H < D) (hvD:8*(v+H) < D^3) :
  ((T3 v H D).card:E)<=(2*(v:E)/(D:E))^(1/3:E)+1:=by
 let S:=T3 v H D;let t:=S.card
 by_cases ht:t<=1
 ·
  have:(S.card:E)<=1:=by exact_mod_cast ht
  linarith [rpow_nonneg (by positivity:(0:E)<=2*(v:E)/(D:E)) (1/3:E)]
 ·
  let emb:=S.orderEmbOfFin rfl;have hvR:(0:E) < (v:E):=by exact_mod_cast hv
  have hDR:(0:E) < (D:E):=by exact_mod_cast hD
  have z3:∀ i:ℕ,(hi:i+1 < t) -> ((D:E)^4/(2*(v:E)))^(1/3:E) <= ((emb ⟨i+1,hi⟩:E)-(emb ⟨i,by omega⟩:E)):=by
   intro i hi;set p1:ℕ:=emb ⟨i,by omega⟩;set p2:ℕ:=emb ⟨i+1,hi⟩;have w1:p1∈S:=oem S rfl ⟨i,by omega⟩;have w0:p2∈S:=oem S rfl ⟨i+1,hi⟩;have u5:p1 < p2:=emb.strictMono (by show i < i+1;omega);set a:ℕ:=p2-p1
   have v2:0 < a:=by omega
   have w4:p2=p1+a:=by omega
   rcases mf.mp w1 with ⟨hp1_ico,hp1_pr,j1,hj1_ioo,m1,hm1⟩;rcases mf.mp w0 with ⟨hp2_ico,_,j2,hj2_ioo,m2,hm2⟩;have q4:D<=p1:=(mfo.mp hp1_ico).1;have u3:p2 < 2*D:=(mfo.mp hp2_ico).2
   have q3:a < p1:=by omega
   let I:ℤ:=-((2*(p1:ℤ)-(a:ℤ))*(m1:ℤ))+(2*(p1:ℤ)+3*(a:ℤ))*(m2:ℤ)
   have u0:I≠0:=by
    intro hI0
    have w8:(p1:ℤ)∣(a:ℤ)*((m1:ℤ)+3*(m2:ℤ)):=by
     refine ⟨2*((m1:ℤ)-(m2:ℤ)),?_⟩;dsimp [I] at hI0;linarith
    have w9:p1∣a*(m1+3*m2):=by
     have:((p1:ℕ):ℤ)∣((a*(m1+3*m2):ℕ):ℤ):=by push_cast;exact w8
     exact Int.ofNat_dvd.mp this
    rcases hp1_pr.dvd_mul.mp w9 with hpa | hpm
    · exact not_le_of_gt q3 (Nat.le_of_dvd v2 hpa)
    ·
     have u1:0 < m1:=by
      by_contra h0;simp only [Nat.not_lt,Nat.le_zero] at h0
      rw [h0,mul_zero] at hm1;have:=(mfi.mp hj1_ioo).1;omega
     have u9:m1*D^2<=v+H:=by
      calc
       m1*D^2<=m1*p1^2:=Nat.mul_le_mul_left m1 (Nat.pow_le_pow_left q4 2)
       _ = p1^2*m1:=mul_comm _ _
       _ = v+j1:=hm1.symm
       _ <= v+H:=by have:=(mfi.mp hj1_ioo).2;omega
     have u7:m2*D^2<=v+H:=by
      calc
       m2*D^2<=m2*p2^2:=Nat.mul_le_mul_left m2 (Nat.pow_le_pow_left (by omega) 2)
       _ = p2^2*m2:=mul_comm _ _
       _ = v+j2:=hm2.symm
       _ <= v+H:=by have:=(mfi.mp hj2_ioo).2;omega
     have q9:m1+3*m2 < p1:=by
      have w5:(m1+3*m2)*D^2<=4*(v+H):=by nlinarith
      have z1:(m1+3*m2)*D^2 < D*D^2:=by
       calc
        (m1+3*m2)*D^2<=4*(v+H):=w5
        _ < D^3:=by omega
        _ = D*D^2:=by ring
      have z9:m1+3*m2 < D:=Nat.lt_of_mul_lt_mul_right z1;omega
     exact not_le_of_gt q9 (Nat.le_of_dvd (by omega) hpm)
   have z4:(1:E) <= |(I:E)|:=by
    have:(1:ℤ) <= |I|:=Int.one_le_abs u0
    exact_mod_cast this
   have q0:(0:E) < (p1:E):=by exact_mod_cast (show 0 < p1 by omega)
   have q2:(0:E) < (p2:E):=by exact_mod_cast (show 0 < p2 by omega)
   have q1:(p2:E)=(p1:E)+(a:E):=by exact_mod_cast w4
   have z0:(m1:E)=((v:E)+(j1:E))/(p1:E)^2:=by
    have h:(v:E)+(j1:E)=(p1:E)^2*(m1:E):=by exact_mod_cast hm1
    field_simp [q0.ne'];linarith
   have u8:(m2:E)=((v:E)+(j2:E))/((p1:E)+(a:E))^2:=by
    have h:(v:E)+(j2:E)=((p1:E)+(a:E))^2*(m2:E):=by rw [← q1];exact_mod_cast hm2
    field_simp [(q1 ▸ q2).ne'];linarith
   have q6:(I:E) = (v:E)*(a:E)^3/((p1:E)^2*((p1:E)+(a:E))^2) + (-(2*(p1:E)-(a:E))*(j1:E)/(p1:E)^2 + (2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2):=by
    have v1:(I:E)=-(2*(p1:E)-(a:E))*(m1:E) + (2*(p1:E)+3*(a:E))*(m2:E):=by dsimp [I];push_cast;ring
    rw [v1,z0,u8];have hid:=K0 (p1:E) (a:E) q0.ne' (q1 ▸ q2).ne';have w5:=congrArg (fun z=>(v:E)*z) hid;ring_nf at w5 ⊢;linarith
   have v8:|(v:E)*(a:E)^3/((p1:E)^2*((p1:E)+(a:E))^2)| <= (v:E)*(a:E)^3/(D:E)^4:=by
    rw [aon (by positivity)];have w2:(D:E)<=(p1:E):=by exact_mod_cast q4
    have u4:(D:E)<=(p1:E)+(a:E):=by rw [← q1];exact_mod_cast (show D<=p2 by omega)
    have v0:(D:E)^4<=(p1:E)^2*((p1:E)+(a:E))^2:=by
     calc
      (D:E)^4=(D:E)^2*(D:E)^2:=by ring
      _ <= (p1:E)^2*((p1:E)+(a:E))^2 :=mul_le_mul (pow_le_pow_left₀ hDR.le w2 2) (pow_le_pow_left₀ hDR.le u4 2) (by positivity) (by positivity)
    exact dll (by positivity) (pow_pos hDR 4) v0
   have u2:|-(2*(p1:E)-(a:E))*(j1:E)/(p1:E)^2 + (2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2| < 1/2:=by
    have w2:(D:E)<=(p1:E):=by exact_mod_cast q4
    have z7:(a:E)<=(p1:E):=by exact_mod_cast q3.le
    have w7:(j1:E)<=(H:E):=by exact_mod_cast (mfi.mp hj1_ioo).2.le
    have w6:(j2:E)<=(H:E):=by exact_mod_cast (mfi.mp hj2_ioo).2.le
    have ht1:|-(2*(p1:E)-(a:E))*(j1:E)/(p1:E)^2| <= 2*(H:E)/(D:E):=by
     rw [abs_div,abs_mul,abs_neg,aon (by linarith),aon (ncn j1),aop (sq_pos_of_pos q0)]
     calc
      (2*(p1:E)-(a:E))*(j1:E)/(p1:E)^2
        <= (2*(p1:E))*(H:E)/(p1:E)^2:=by
       apply dlr _ (sq_nonneg _);exact mul_le_mul (by linarith [(ncn a:(0:E)<=(a:E))]) w7 (ncn j1) (by positivity)
      _ = 2*(H:E)/(p1:E):=by field_simp [q0.ne']
      _ <= 2*(H:E)/(D:E):=dll (by positivity) hDR w2
    have ht2:|(2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2| <= 5*(H:E)/(D:E):=by
     rw [abs_div,abs_mul,aon (by positivity),aon (ncn j2),aop (sq_pos_of_pos (by positivity))]
     calc
      (2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2
        <= (5*(p1:E))*(H:E)/(p1:E)^2:=by
       have u6:(2*(p1:E)+3*(a:E))*(j2:E)<=(5*(p1:E))*(H:E) :=mul_le_mul (by linarith) w6 (ncn j2) (by positivity);have v0:(p1:E)^2<=((p1:E)+(a:E))^2 :=pow_le_pow_left₀ q0.le (by linarith [(ncn a:(0:E)<=(a:E))]) 2
       calc
        (2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2
          <= (5*(p1:E))*(H:E)/((p1:E)+(a:E))^2 :=
         dlr u6 (by positivity)
        _ <= (5*(p1:E))*(H:E)/(p1:E)^2 :=dll (by positivity) (sq_pos_of_pos q0) v0
      _ = 5*(H:E)/(p1:E):=by field_simp [q0.ne']
      _ <= 5*(H:E)/(D:E):=dll (by positivity) hDR w2
    have z5:7*(H:E)/(D:E) < 1/2:=by
     rw [div_lt_div_iff₀ hDR (by norm_num)]
     have:14*(H:E) < (D:E):=by exact_mod_cast hHD
     linarith
    calc
     _ <= |-(2*(p1:E)-(a:E))*(j1:E)/(p1:E)^2| +
       |(2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2|:=abs_add_le _ _
     _ <= 2*(H:E)/(D:E)+5*(H:E)/(D:E):=add_le_add ht1 ht2
     _ = 7*(H:E)/(D:E):=by ring
     _ < 1/2:=z5
   have q7:1/2<=(v:E)*(a:E)^3/(D:E)^4:=by
    have z8:|(I:E)| <= |(v:E)*(a:E)^3/((p1:E)^2*((p1:E)+(a:E))^2)| +
      |-(2*(p1:E)-(a:E))*(j1:E)/(p1:E)^2 + (2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2|:=by
     rw [q6];exact abs_add_le _ _
    linarith
   have ha3:(D:E)^4/(2*(v:E))<=(a:E)^3:=by
    rw [div_le_iff₀ (by positivity)];have h1:=(le_div_iff₀ (pow_pos hDR 4)).mp q7;linarith
   have hrp:=rpl (by positivity) ha3 (by norm_num:(0:E)<=1/3);rw [← rpn (a:E) 3,← rpm (ncn a)] at hrp;norm_num at hrp;have v9:(p2:E)-(p1:E)=(a:E):=by rw [q1];ring
   rwa [v9]
  let eAt:ℕ->E:=fun i=>if hi:i < t then (emb ⟨i,hi⟩:E) else 0
  have v4:∑ i∈rg (t-1),(eAt (i+1)-eAt i)=eAt (t-1)-eAt 0:=by
   have z2:∀ k:ℕ,∑ i∈rg k,(eAt (i+1)-eAt i)=eAt k-eAt 0:=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>rw [sum_range_succ,ih];ring
   exact z2 (t-1)
  have v5:eAt (t-1)-eAt 0<=(D:E):=by
   have h1:t-1 < t:=by omega
   have h0:0 < t:=by omega
   have hhi:=(mfo.mp (mf.mp (oem S rfl ⟨t-1,h1⟩)).1).2;have hlo:=(mfo.mp (mf.mp (oem S rfl ⟨0,h0⟩)).1).1;have o1:(emb ⟨t-1,h1⟩:E)<=2*(D:E):=by exact_mod_cast hhi.le
   have o0:(D:E)<=(emb ⟨0,h0⟩:E):=by exact_mod_cast hlo
   rw [show eAt (t-1)=(emb ⟨t-1,h1⟩:E) from dif_pos h1,show eAt 0=(emb ⟨0,h0⟩:E) from dif_pos h0];linarith
  have v7:((t-1:ℕ):E)*((D:E)^4/(2*(v:E)))^(1/3:E)<=(D:E):=by
   calc
    ((t-1:ℕ):E)*((D:E)^4/(2*(v:E)))^(1/3:E)
      = ∑ _i∈rg (t-1),((D:E)^4/(2*(v:E)))^(1/3:E):=by simp
    _ <= ∑ i∈rg (t-1),(eAt (i+1)-eAt i):=by
     apply sls;intro i hi;have q8:i+1 < t:=by have:=mrg.mp hi;omega
     have hi0:i < t:=by omega
     rw [show eAt (i+1)=(emb ⟨i+1,q8⟩:E) from dif_pos q8,show eAt i=(emb ⟨i,hi0⟩:E) from dif_pos hi0];exact z3 i q8
    _ = eAt (t-1)-eAt 0:=v4
    _ <= (D:E):=v5
  have q5:0 < ((D:E)^4/(2*(v:E)))^(1/3:E):=rpow_pos_of_pos (by positivity) _;have w3:((t-1:ℕ):E)<=(D:E)/((D:E)^4/(2*(v:E)))^(1/3:E) :=(le_div_iff₀ q5).mpr v7
  have v6:(D:E)/((D:E)^4/(2*(v:E)))^(1/3:E) = (2*(v:E)/(D:E))^(1/3:E):=by
   rw [div_rpow (by positivity) (by positivity),div_rpow (by positivity) hDR.le,← rpn (D:E) 4,← rpm hDR.le]
   have v3:(D:E)^(1/3:E)*(D:E)=(D:E)^(((4:ℕ):E)*(1/3:E)):=by
    conv_lhs=>arg 2;rw [← rpow_one (D:E)]
    rw [← rpa hDR];push_cast;norm_num
   field_simp [(rpow_pos_of_pos (by positivity:(0:E) < 2*(v:E)) (1/3:E)).ne',(rpow_pos_of_pos hDR (1/3:E)).ne',(rpow_pos_of_pos hDR (((4:ℕ):E)*(1/3:E))).ne']
   calc
    (D:E)*(D:E)^(1/3:E)=(D:E)^(1/3:E)*(D:E):=mul_comm _ _
    _ = (D:E)^(((4:ℕ):E)*(1/3:E)):=v3
    _ = (D:E)^((4:E)/3):=by push_cast;congr 1;ring
  rw [v6] at w3
  have z6:(S.card:E)=((t-1:ℕ):E)+1:=by
   have h1:1<=t:=by omega
   change (t:E)=((t-1:ℕ):E)+1;rw [Nat.cast_sub h1,Nat.cast_one];ring
  linarith
lemma H5 (d a b:E) (hd:d≠0) (hda:d+a≠0) (hdb:d+b≠0) :
  (b-a)/d^2-b/(d+a)^2+a/(d+b)^2 = a*b*(b-a)*(3*d^2+2*d*(a+b)+a*b) / (d^2*(d+a)^2*(d+b)^2):=by
 field_simp [hd,hda,hdb];ring
lemma H6 (d0 a b:E) (f:E->E)
  (ha:a≠0) (hb:b≠0) (hba:b-a≠0) (hbpa:b+a≠0) :
  a*b*(b-a)*(b+a) * T9 ![d0,d0+a,d0+b,d0+b+a] (f ∘ ![d0,d0+a,d0+b,d0+b+a]) = -(b-a)*f d0+(b+a)*f (d0+a)-(b+a)*f (d0+b)+(b-a)*f (d0+b+a):=by
 let xs:Fin 4->E:=![d0,d0+a,d0+b,d0+b+a];change a*b*(b-a)*(b+a)*T9 xs (f ∘ xs)=_;unfold T9;rw [Fin.sum_univ_four];have he0:(Finset.univ.erase (0:Fin 4))={1,2,3}:=by decide
 have he1:(Finset.univ.erase (1:Fin 4))={0,2,3}:=by decide
 have he2:(Finset.univ.erase (2:Fin 4))={0,1,3}:=by decide
 have he3:(Finset.univ.erase (3:Fin 4))={0,1,2}:=by decide
 rw [he0,he1,he2,he3];have hp0:∏ i∈({1,2,3}:Finset (Fin 4)),(xs 0-xs i) = (xs 0-xs 1)*((xs 0-xs 2)*(xs 0-xs 3)):=by rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
 have hp1:∏ i∈({0,2,3}:Finset (Fin 4)),(xs 1-xs i) = (xs 1-xs 0)*((xs 1-xs 2)*(xs 1-xs 3)):=by rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
 have hp2:∏ i∈({0,1,3}:Finset (Fin 4)),(xs 2-xs i) = (xs 2-xs 0)*((xs 2-xs 1)*(xs 2-xs 3)):=by rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
 have hp3:∏ i∈({0,1,2}:Finset (Fin 4)),(xs 3-xs i) = (xs 3-xs 0)*((xs 3-xs 1)*(xs 3-xs 2)):=by rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
 rw [hp0,hp1,hp2,hp3];have h0:xs 0=d0:=rfl;have h1:xs 1=d0+a:=rfl;have h2:xs 2=d0+b:=rfl;have h3:xs 3=d0+b+a:=rfl;simp only [Function.comp_apply,h0,h1,h2,h3];have w1:d0-(d0+a)≠0:=by intro h;apply ha;linarith
 have w0:d0-(d0+b)≠0:=by intro h;apply hb;linarith
 have q9:d0-(d0+b+a)≠0:=by intro h;apply hbpa;linarith
 have q8:d0+a-d0≠0:=by intro h;apply ha;linarith
 have q7:d0+a-(d0+b)≠0:=by intro h;apply hba;linarith
 have q6:d0+a-(d0+b+a)≠0:=by intro h;apply hb;linarith
 have q5:d0+b-d0≠0:=by intro h;apply hb;linarith
 have q4:d0+b-(d0+a)≠0:=by intro h;apply hba;linarith
 have q3:d0+b-(d0+b+a)≠0:=by intro h;apply ha;linarith
 have q2:d0+b+a-d0≠0:=by intro h;apply hbpa;linarith
 have q1:d0+b+a-(d0+a)≠0:=by intro h;apply hb;linarith
 have q0:d0+b+a-(d0+b)≠0:=by intro h;apply ha;linarith
 field_simp [w1,w0,q9,q8,q7,q6,q5,q4,q3,q2,q1,q0];ring
set_option maxHeartbeats 1200000 in
lemma G8 {v H D:ℕ} (d0 d1 d2:ℕ)
  (hv:1<=v) (hD:1<=D) (hH:1<=H) (hHD2:256*H*D^2 < 3*v)
  (hd0:d0∈T3 v H D) (hd1:d1∈T3 v H D)
  (hd2:d2∈T3 v H D) (h01:d0 < d1) (h12:d1 < d2) :
  ((D:E)^4/(22*(v:E)))^(1/3:E)<=(d2:E)-(d0:E):=by
 have hvR:(0:E) < (v:E):=by exact_mod_cast hv
 have hDR:(0:E) < (D:E):=by exact_mod_cast hD
 have hHR:(0:E) < (H:E):=by exact_mod_cast hH
 rcases (mf.mp hd0).2.2 with ⟨j0,hj0_ioo,m0,hm0⟩;rcases (mf.mp hd1).2.2 with ⟨j1,hj1_ioo,m1,hm1⟩;rcases (mf.mp hd2).2.2 with ⟨j2,hj2_ioo,m2,hm2⟩;set a:ℕ:=d1-d0;set b:ℕ:=d2-d0;have v9:1<=a:=by omega
 have w2:1<=b-a:=by omega
 have v4:d1=d0+a:=by omega
 have v3:d2=d0+b:=by omega
 have v5:D<=d0:=(mfo.mp (mf.mp hd0).1).1;have v2:d2 < 2*D:=(mfo.mp (mf.mp hd2).1).2;let A2:ℤ:=((b-a:ℕ):ℤ)*(m0:ℤ)-(b:ℤ)*(m1:ℤ)+(a:ℤ)*(m2:ℤ);have v6:(0:E) < (d0:E):=by exact_mod_cast (show 0 < d0 by omega)
 have u5:(0:E) < (d1:E):=by exact_mod_cast (show 0 < d1 by omega)
 have u4:(0:E) < (d2:E):=by exact_mod_cast (show 0 < d2 by omega)
 have v0:(m0:E)=((v:E)+(j0:E))/(d0:E)^2:=by
  have h:(v:E)+(j0:E)=(d0:E)^2*(m0:E):=by exact_mod_cast hm0
  field_simp [v6.ne'];linarith
 have w9:(m1:E)=((v:E)+(j1:E))/(d1:E)^2:=by
  have h:(v:E)+(j1:E)=(d1:E)^2*(m1:E):=by exact_mod_cast hm1
  field_simp [u5.ne'];linarith
 have w8:(m2:E)=((v:E)+(j2:E))/(d2:E)^2:=by
  have h:(v:E)+(j2:E)=(d2:E)^2*(m2:E):=by exact_mod_cast hm2
  field_simp [u4.ne'];linarith
 have q2:(d1:E)=(d0:E)+(a:E):=by exact_mod_cast v4
 have q1:(d2:E)=(d0:E)+(b:E):=by exact_mod_cast v3
 have q3:((b-a:ℕ):E)=(b:E)-(a:E):=by rw [Nat.cast_sub (by omega)]
 let main2:E:=(v:E)*((a:E)*(b:E)*((b:E)-(a:E)) * (3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E)) / ((d0:E)^2*(d1:E)^2*(d2:E)^2))
 let err2:E:=((b:E)-(a:E))*(j0:E)/(d0:E)^2 -
   (b:E)*(j1:E)/(d1:E)^2+(a:E)*(j2:E)/(d2:E)^2
 have z5:(A2:E)=main2+err2:=by
  have u6:(A2:E)=((b:E)-(a:E))*(m0:E)-(b:E)*(m1:E)+(a:E)*(m2:E):=by dsimp [A2];push_cast;rw [q3]
  rw [u6,v0,w9,w8];have hid:=H5 (d0:E) (a:E) (b:E) v6.ne' (q2 ▸ u5).ne' (q1 ▸ u4).ne';rw [← q2,← q1] at hid
  have w6:((b:E)-(a:E))*(((v:E)+(j0:E))/(d0:E)^2) -
    (b:E)*(((v:E)+(j1:E))/(d1:E)^2) +
    (a:E)*(((v:E)+(j2:E))/(d2:E)^2) =
    (v:E)*(((b:E)-(a:E))/(d0:E)^2-(b:E)/(d1:E)^2+(a:E)/(d2:E)^2)+err2:=by
   dsimp [err2];ring
  rw [w6,hid]
 have q6:(D:E)<=(d0:E):=by exact_mod_cast v5
 have q5:(D:E)<=(d1:E):=by exact_mod_cast (show D<=d1 by omega)
 have q4:(D:E)<=(d2:E):=by exact_mod_cast (show D<=d2 by omega)
 have z3:(d0:E)<=2*(D:E):=by exact_mod_cast (show d0<=2*D by omega)
 have z2:(d1:E)<=2*(D:E):=by exact_mod_cast (show d1<=2*D by omega)
 have z1:(d2:E)<=2*(D:E):=by exact_mod_cast v2.le
 have z9:(a:E)<=(D:E):=by exact_mod_cast (show a<=D by omega)
 have z8:(b:E)<=(D:E):=by exact_mod_cast (show b<=D by omega)
 have z4:(1:E)<=(a:E):=by exact_mod_cast v9
 have u7:(1:E)<=(b:E)-(a:E):=by rw [← q3];exact_mod_cast w2
 have q7:(0:E)<=(b:E)-(a:E):=by linarith
 have u1:3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(64*(D:E)^4)<=main2:=by
  dsimp [main2]
  have w7:3*(D:E)^2<=3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E):=by
   nlinarith [sq_nonneg ((d0:E)-(D:E)),mul_nonneg v6.le (by positivity:(0:E)<=(a:E)+(b:E)),mul_nonneg (ncn a:(0:E)<=(a:E)) (ncn b:(0:E)<=(b:E))]
  have v1:(d0:E)^2*(d1:E)^2*(d2:E)^2<=64*(D:E)^6:=by
   have h0:(d0:E)^2<=4*(D:E)^2:=by nlinarith
   have h1:(d1:E)^2<=4*(D:E)^2:=by nlinarith
   have h2:(d2:E)^2<=4*(D:E)^2:=by nlinarith
   have h01:(d0:E)^2*(d1:E)^2<=16*(D:E)^4:=by
    calc
     (d0:E)^2*(d1:E)^2<=(4*(D:E)^2)*(4*(D:E)^2) :=mul_le_mul h0 h1 (sq_nonneg _) (by positivity)
     _ = 16*(D:E)^4:=by ring
   calc
    (d0:E)^2*(d1:E)^2*(d2:E)^2<=(16*(D:E)^4)*(4*(D:E)^2) :=mul_le_mul h01 h2 (sq_nonneg _) (by positivity)
    _ = 64*(D:E)^6:=by ring
  have h1:3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(64*(D:E)^4) = (v:E)*((a:E)*(b:E)*((b:E)-(a:E))*(3*(D:E)^2)/(64*(D:E)^6)):=by field_simp [hDR.ne']
  rw [h1]
  conv_rhs=>rw [← mul_div_assoc]
  rw [le_div_iff₀ (by positivity)];have q9:0<=(v:E)*((a:E)*(b:E)*((b:E)-(a:E))):=by positivity
  calc
   (v:E)*((a:E)*(b:E)*((b:E)-(a:E))*(3*(D:E)^2)/(64*(D:E)^6)) * ((d0:E)^2*(d1:E)^2*(d2:E)^2)
     <= (v:E)*((a:E)*(b:E)*((b:E)-(a:E))*(3*(D:E)^2)/(64*(D:E)^6)) * (64*(D:E)^6):=mll v1 (by positivity)
   _ = (v:E)*((a:E)*(b:E)*((b:E)-(a:E)))*(3*(D:E)^2):=by field_simp [hDR.ne']
   _ <= (v:E)*((a:E)*(b:E)*((b:E)-(a:E))) * (3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E)) :=mll w7 q9
   _ = (v:E)*((a:E)*(b:E)*((b:E)-(a:E)) * (3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E))):=by ring
 have u2:main2<=21*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4:=by
  dsimp [main2]
  have w7:3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E)<=21*(D:E)^2:=by
   have h0:(d0:E)^2<=4*(D:E)^2:=by nlinarith
   have h1:2*(d0:E)*((a:E)+(b:E))<=8*(D:E)^2:=by nlinarith
   have h2:(a:E)*(b:E)<=(D:E)^2:=by nlinarith
   linarith
  have v1:(D:E)^6<=(d0:E)^2*(d1:E)^2*(d2:E)^2:=by
   have h0:(D:E)^2<=(d0:E)^2:=pow_le_pow_left₀ hDR.le q6 2;have h1:(D:E)^2<=(d1:E)^2:=pow_le_pow_left₀ hDR.le q5 2;have h2:(D:E)^2<=(d2:E)^2:=pow_le_pow_left₀ hDR.le q4 2
   have h01:(D:E)^4<=(d0:E)^2*(d1:E)^2:=by
    calc
     (D:E)^4=(D:E)^2*(D:E)^2:=by ring
     _ <= (d0:E)^2*(d1:E)^2:=mul_le_mul h0 h1 (by positivity) (by positivity)
   calc
    (D:E)^6=(D:E)^4*(D:E)^2:=by ring
    _ <= (d0:E)^2*(d1:E)^2*(d2:E)^2:=mul_le_mul h01 h2 (by positivity) (by positivity)
  calc
   (v:E)*((a:E)*(b:E)*((b:E)-(a:E)) * (3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E)) / ((d0:E)^2*(d1:E)^2*(d2:E)^2))
     <= (v:E)*((a:E)*(b:E)*((b:E)-(a:E))*(21*(D:E)^2)/(D:E)^6):=by
    have z0:(a:E)*(b:E)*((b:E)-(a:E)) * (3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E)) / ((d0:E)^2*(d1:E)^2*(d2:E)^2) <= (a:E)*(b:E)*((b:E)-(a:E))*(21*(D:E)^2)/(D:E)^6:=by
     calc
      _ <= (a:E)*(b:E)*((b:E)-(a:E))*(21*(D:E)^2) / ((d0:E)^2*(d1:E)^2*(d2:E)^2):=by
       apply dlr _ (by positivity);exact mll w7 (by positivity)
      _ <= _:=dll (by positivity) (pow_pos hDR 6) v1
    exact mll z0 hvR.le
   _ = 21*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4:=by field_simp [hDR.ne']
 have w1:|err2| <= 2*(b:E)*(H:E)/(D:E)^2:=by
  dsimp [err2];have hj0:(j0:E)<=(H:E):=by exact_mod_cast (mfi.mp hj0_ioo).2.le
  have hj1:(j1:E)<=(H:E):=by exact_mod_cast (mfi.mp hj1_ioo).2.le
  have hj2:(j2:E)<=(H:E):=by exact_mod_cast (mfi.mp hj2_ioo).2.le
  have ht0:|((b:E)-(a:E))*(j0:E)/(d0:E)^2| <= ((b:E)-(a:E))*(H:E)/(D:E)^2:=by
   rw [aon (by positivity)]
   exact div_le_div₀ (by positivity)
    (mll hj0 q7) (sq_pos_of_pos hDR) (pow_le_pow_left₀ hDR.le q6 2)
  have ht1:|(b:E)*(j1:E)/(d1:E)^2| <= (b:E)*(H:E)/(D:E)^2:=by
   rw [aon (by positivity)]
   exact div_le_div₀ (by positivity) (mll hj1 (ncn b))
    (sq_pos_of_pos hDR) (pow_le_pow_left₀ hDR.le q5 2)
  have ht2:|(a:E)*(j2:E)/(d2:E)^2| <= (a:E)*(H:E)/(D:E)^2:=by
   rw [aon (by positivity)]
   exact div_le_div₀ (by positivity) (mll hj2 (ncn a))
    (sq_pos_of_pos hDR) (pow_le_pow_left₀ hDR.le q4 2)
  have z7:=abs_add_le (((b:E)-(a:E))*(j0:E)/(d0:E)^2 -
    (b:E)*(j1:E)/(d1:E)^2) ((a:E)*(j2:E)/(d2:E)^2)
  have z6:=abs_sub (((b:E)-(a:E))*(j0:E)/(d0:E)^2)
    ((b:E)*(j1:E)/(d1:E)^2)
  have o1:((b:E)-(a:E))*(H:E)/(D:E)^2+(b:E)*(H:E)/(D:E)^2 + (a:E)*(H:E)/(D:E)^2=2*(b:E)*(H:E)/(D:E)^2:=by ring
  linarith
 have w0:2*(b:E)*(H:E)/(D:E)^2 <
   (1/2:E)*(3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(64*(D:E)^4)):=by
  have h1:256*(H:E)*(D:E)^2 < 3*(v:E):=by exact_mod_cast hHD2
  have h2:1<=(a:E)*((b:E)-(a:E)):=by nlinarith
  have h3:256*(H:E)*(D:E)^2 < 3*(v:E)*(a:E)*((b:E)-(a:E)):=by nlinarith
  have v7:(0:E) < (b:E):=by exact_mod_cast (show 0 < b by omega)
  rw [div_lt_iff₀ (sq_pos_of_pos hDR)];have u8:(1/2:E)*(3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(64*(D:E)^4))*(D:E)^2 = 3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(128*(D:E)^2):=by field_simp [hDR.ne'];ring
  rw [u8,lt_div_iff₀ (by positivity)];have h4:=mul_lt_mul_of_pos_right h3 v7;linarith
 have w4:(0:E) < (A2:E):=by
  have:=(abs_le.mp w1).1
  have o0:(0:E)<=3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(64*(D:E)^4):=by positivity
  linarith
 have w5:(1:E)<=(A2:E):=by
  have:(0:ℤ) < A2:=by exact_mod_cast w4
  exact_mod_cast (show (1:ℤ)<=A2 by omega)
 have u0:(A2:E)<=22*(v:E)*(b:E)^3/(D:E)^4:=by
  have q0:|err2| <= (v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4:=by
   have hnn:(0:E)<=(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4:=by positivity
   have o2:(1/2:E)*(3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(64*(D:E)^4)) = (3/128:E)*((v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4):=by ring
   linarith
  have u9:(A2:E)<=22*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4:=by
   have h21:21*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4 = 21*((v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4):=by ring
   have h22:22*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4 = 22*((v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4):=by ring
   have:=(abs_le.mp q0).2
   linarith
  have v8:(a:E)*(b:E)*((b:E)-(a:E))<=(b:E)^3:=by
   have w3:(a:E)<=(b:E):=by exact_mod_cast (show a<=b by omega)
   have q8:(b:E)-(a:E)<=(b:E):=by linarith [(ncn a:(0:E)<=(a:E))]
   calc
    (a:E)*(b:E)*((b:E)-(a:E))
      <= (b:E)*(b:E)*(b:E):=by
     have h1:(a:E)*(b:E)<=(b:E)*(b:E):=mlr w3 (ncn b);exact mul_le_mul h1 q8 q7 (by positivity)
    _ = (b:E)^3:=by ring
  calc
   (A2:E)<=22*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4:=u9
   _ <= 22*(v:E)*(b:E)^3/(D:E)^4:=by
    apply dlr _ (pow_nonneg hDR.le 4);have o3:=mll v8 (by positivity:(0:E)<=22*(v:E));have hL:22*(v:E)*(a:E)*(b:E)*((b:E)-(a:E)) = 22*(v:E)*((a:E)*(b:E)*((b:E)-(a:E))):=by ring
    linarith
 have hb3:(D:E)^4/(22*(v:E))<=(b:E)^3:=by
  rw [div_le_iff₀ (by positivity)]
  have:=(le_div_iff₀ (pow_pos hDR 4)).mp (w5.trans u0)
  linarith
 have hrp:=rpl (by positivity) hb3 (by norm_num:(0:E)<=1/3);rw [← rpn (b:E) 3,← rpm (ncn b)] at hrp;norm_num at hrp;have u3:(d2:E)-(d0:E)=(b:E):=by rw [q1];ring
 rwa [u3]
set_option maxHeartbeats 800000 in
lemma G7 {v H D d0 a b:ℕ}
  (hv:1<=v) (hD:1<=D) (hH:1<=H) (hHD:704*H < D)
  (ha_pos:0 < a) (hb_ge2a:2*a<=b)
  (ha_lb:(1/22:E)<=(v:E)*(a:E)^3/(D:E)^4)
  (hd0_S:d0∈T3 v H D) (hd0a_S:d0+a∈T3 v H D)
  (hd2_S:d0+b∈T3 v H D) (hd2a_S:d0+b+a∈T3 v H D) :
  ((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E)<=(b:E):=by
 have hvR:(0:E) < (v:E):=by exact_mod_cast hv
 have hDR:(0:E) < (D:E):=by exact_mod_cast hD
 have hHR:(0:E) < (H:E):=by exact_mod_cast hH
 have q7:(0:E) < (a:E):=by exact_mod_cast ha_pos
 rcases (mf.mp hd0_S).2.2 with ⟨j0,hj0_ioo,m0,hm0⟩;rcases (mf.mp hd0a_S).2.2 with ⟨j1,hj1_ioo,m1,hm1⟩;rcases (mf.mp hd2_S).2.2 with ⟨j2,hj2_ioo,m2,hm2⟩;rcases (mf.mp hd2a_S).2.2 with ⟨j3,hj3_ioo,m3,hm3⟩
 let xs:Fin 4->E:=![((d0:ℕ):E),((d0+a:ℕ):E),((d0+b:ℕ):E),((d0+b+a:ℕ):E)]
 have q8:StrictMono xs:=by
  intro u w huw
  fin_cases u <;> fin_cases w <;> simp_all [xs] <;> norm_cast <;> omega
 have q4:D<=d0:=(mfo.mp (mf.mp hd0_S).1).1;have w4:d0+b+a < 2*D:=(mfo.mp (mf.mp hd2a_S).1).2;let f:E->E:=fun u=>(v:E)/u^2;have v6:xs 0=(d0:E):=rfl;have u3:xs (Fin.last 3)=((d0+b+a:ℕ):E):=rfl
 have u0:ContDiffOn E 3 f (Icc (xs 0) (xs 3)):=by
  intro u hu;have w8:0 < u:=ltl (by rw [v6];exact_mod_cast (show 0 < d0 by omega)) hu.1;exact (K1 (v:E) 2 3 w8.ne').contDiffWithinAt
 obtain ⟨ξ,hξ_ioo,hξ_eq⟩ :=L0 (by decide:1<=3) xs f q8 u0;have hξ_lo:(D:E)<=ξ:=ltr (by rw [v6];exact_mod_cast q4) hξ_ioo.1.le
 have hξ_hi:ξ<=2*(D:E):=ltr hξ_ioo.2.le (by rw [u3];exact_mod_cast w4.le);have hξ_pos:0 < ξ:=ltl hDR hξ_lo;have v9:iteratedDeriv 3 f ξ=-24*(v:E)/ξ^5 :=G1 (v:E) hξ_pos
 have w3:T9 xs (f ∘ xs)=-4*(v:E)/ξ^5:=by
  rw [hξ_eq,v9];have u5:((3:ℕ).factorial:E)=6:=by norm_num [Nat.factorial]
  rw [u5];ring
 have v2:(a:E)≠0:=q7.ne';have q2:(0:E) < (b:E):=by exact_mod_cast (show 0 < b by omega)
 have q0:(0:E) < (b:E)-(a:E):=by
  have:(2:E)*(a:E)<=(b:E):=by exact_mod_cast hb_ge2a
  linarith
 have q1:(0:E) < (b:E)+(a:E):=by positivity
 let A3:ℤ:=-(((b-a:ℕ):ℤ)*(m0:ℤ)) + ((b+a:ℕ):ℤ)*(m1:ℤ) -
   ((b+a:ℕ):ℤ)*(m2:ℤ) +
   ((b-a:ℕ):ℤ)*(m3:ℤ)
 have q6:∀ d j m:ℕ,D<=d->v+j=d^2*m->(m:E)=f (d:E)+(j:E)/(d:E)^2:=by
  intro d j m hd hvm;have v1:(0:E) < (d:E):=by exact_mod_cast (show 0 < d by omega)
  have h:(v:E)+(j:E)=(d:E)^2*(m:E):=by exact_mod_cast hvm
  dsimp [f];field_simp [v1.ne'];linarith
 have q3:(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E)) * T9 xs (f ∘ xs) = -((b:E)-(a:E))*f (d0:E)+((b:E)+(a:E))*f ((d0+a:ℕ):E) -
   ((b:E)+(a:E))*f ((d0+b:ℕ):E)+((b:E)-(a:E))*f ((d0+b+a:ℕ):E):=by
  have w7:xs=![(d0:E),(d0:E)+(a:E),(d0:E)+(b:E),(d0:E)+(b:E)+(a:E)]:=by ext j;fin_cases j <;> simp [xs,Nat.cast_add]
  rw [w7]
  simpa only [Nat.cast_add] using H6 (d0:E) (a:E) (b:E) f
   v2 q2.ne' q0.ne' q1.ne'
 let err3:E:=-((b:E)-(a:E))*(j0:E)/(d0:E)^2 + ((b:E)+(a:E))*(j1:E)/((d0+a:ℕ):E)^2 -
   ((b:E)+(a:E))*(j2:E)/((d0+b:ℕ):E)^2 +
   ((b:E)-(a:E))*(j3:E)/((d0+b+a:ℕ):E)^2
 have w1:(A3:E) = -4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E))/ξ^5+err3:=by
  have u1:(A3:E)=-((b:E)-(a:E))*(m0:E) + ((b:E)+(a:E))*(m1:E) -
     ((b:E)+(a:E))*(m2:E) +
     ((b:E)-(a:E))*(m3:E):=by
   dsimp [A3];push_cast;rw [Nat.cast_sub (by omega)];ring
  rw [u1,q6 d0 j0 m0 q4 hm0,q6 (d0+a) j1 m1 (by omega) hm1,q6 (d0+b) j2 m2 (by omega) hm2,q6 (d0+b+a) j3 m3 (by omega) hm3];have v7:=congrArg (fun z=>(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E))*z) w3;rw [q3] at v7
  have u2:-((b:E)-(a:E))*(f (d0:E)+(j0:E)/(d0:E)^2) + ((b:E)+(a:E))*(f ((d0+a:ℕ):E)+(j1:E)/((d0+a:ℕ):E)^2) -
     ((b:E)+(a:E))*(f ((d0+b:ℕ):E)+(j2:E)/((d0+b:ℕ):E)^2) +
     ((b:E)-(a:E))*(f ((d0+b+a:ℕ):E)+(j3:E)/((d0+b+a:ℕ):E)^2) =
     (-((b:E)-(a:E))*f (d0:E)+((b:E)+(a:E))*f ((d0+a:ℕ):E) -
      ((b:E)+(a:E))*f ((d0+b:ℕ):E)+((b:E)-(a:E))*f ((d0+b+a:ℕ):E))+err3:=by
   dsimp [err3];ring
  rw [u2,v7];ring
 have q9:|err3| <= 4*(b:E)*(H:E)/(D:E)^2:=by
  have q5:∀ d j:ℕ,D<=d->j∈Finset.Ioo 0 H->(j:E)/(d:E)^2<=(H:E)/(D:E)^2:=by
   intro d j hd hj;have hjR:(j:E)<=(H:E):=by exact_mod_cast (mfi.mp hj).2.le
   have hdg:(D:E)<=(d:E):=by exact_mod_cast hd
   exact div_le_div₀ hHR.le hjR (sq_pos_of_pos hDR) (pow_le_pow_left₀ hDR.le hdg 2)
  dsimp [err3]
  have e1:=abs_add_le
   (-((b:E)-(a:E))*(j0:E)/(d0:E)^2 + ((b:E)+(a:E))*(j1:E)/((d0+a:ℕ):E)^2 -
    ((b:E)+(a:E))*(j2:E)/((d0+b:ℕ):E)^2)
   (((b:E)-(a:E))*(j3:E)/((d0+b+a:ℕ):E)^2)
  have e2:=abs_sub
   (-((b:E)-(a:E))*(j0:E)/(d0:E)^2 + ((b:E)+(a:E))*(j1:E)/((d0+a:ℕ):E)^2)
   (((b:E)+(a:E))*(j2:E)/((d0+b:ℕ):E)^2)
  have e3:=abs_add_le
   (-((b:E)-(a:E))*(j0:E)/(d0:E)^2)
   (((b:E)+(a:E))*(j1:E)/((d0+a:ℕ):E)^2)
  have t0:|-((b:E)-(a:E))*(j0:E)/(d0:E)^2| <= ((b:E)-(a:E))*((H:E)/(D:E)^2):=by
   rw [show -((b:E)-(a:E))*(j0:E)/(d0:E)^2=-(((b:E)-(a:E))*((j0:E)/(d0:E)^2)) by ring,abs_neg,aon (by positivity)];exact mll (q5 d0 j0 q4 hj0_ioo) q0.le
  have t1:|((b:E)+(a:E))*(j1:E)/((d0+a:ℕ):E)^2| <= ((b:E)+(a:E))*((H:E)/(D:E)^2):=by
   rw [mul_div_assoc,aon (by positivity)];exact mll (q5 (d0+a) j1 (by omega) hj1_ioo) q1.le
  have t2:|((b:E)+(a:E))*(j2:E)/((d0+b:ℕ):E)^2| <= ((b:E)+(a:E))*((H:E)/(D:E)^2):=by
   rw [mul_div_assoc,aon (by positivity)];exact mll (q5 (d0+b) j2 (by omega) hj2_ioo) q1.le
  have t3:|((b:E)-(a:E))*(j3:E)/((d0+b+a:ℕ):E)^2| <= ((b:E)-(a:E))*((H:E)/(D:E)^2):=by
   rw [mul_div_assoc,aon (by positivity)];exact mll (q5 (d0+b+a) j3 (by omega) hj3_ioo) q0.le
  have u8:((b:E)-(a:E))*((H:E)/(D:E)^2)+((b:E)+(a:E))*((H:E)/(D:E)^2) + ((b:E)+(a:E))*((H:E)/(D:E)^2)+((b:E)-(a:E))*((H:E)/(D:E)^2) = 4*(b:E)*(H:E)/(D:E)^2:=by ring
  linarith
 let main3:E:=4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E))/ξ^5
 have v4:(v:E)*(a:E)*(b:E)^3/(16*(D:E)^5)<=main3:=by
  have w0:(b:E)/2<=(b:E)-(a:E):=by
   have:2*(a:E)<=(b:E):=by exact_mod_cast hb_ge2a
   linarith
  have w9:2*(v:E)*(a:E)*(b:E)^3 <= 4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E)):=by
   have h1:(b:E)^2/2<=((b:E)-(a:E))*((b:E)+(a:E)):=by
     calc
       (b:E)^2/2=((b:E)/2)*(b:E):=by ring
       _ <= ((b:E)-(a:E))*((b:E)+(a:E)) :=mul_le_mul w0 (by linarith) q2.le q0.le
   have h2:=mll h1 (by positivity:(0:E)<=4*(v:E)*(a:E)*(b:E));have hL:4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E)) = 4*(v:E)*(a:E)*(b:E)*(((b:E)-(a:E))*((b:E)+(a:E))):=by ring
   have hR:4*(v:E)*(a:E)*(b:E)*((b:E)^2/2)=2*(v:E)*(a:E)*(b:E)^3:=by ring
   linarith
  have v0:ξ^5<=32*(D:E)^5:=by
   calc
     ξ^5<=(2*(D:E))^5:=pow_le_pow_left₀ hξ_pos.le hξ_hi 5
     _ = 32*(D:E)^5:=by ring
  calc
   (v:E)*(a:E)*(b:E)^3/(16*(D:E)^5)
       = 2*(v:E)*(a:E)*(b:E)^3/(32*(D:E)^5):=by ring
   _ <= 4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E))/(32*(D:E)^5) :=dlr w9 (by positivity)
   _ <= main3:=dll (by positivity) (pow_pos hξ_pos 5) v0
 have v5:main3<=8*(v:E)*(a:E)*(b:E)^3/(D:E)^5:=by
  have w9:4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E)) <= 8*(v:E)*(a:E)*(b:E)^3:=by
   have h1:((b:E)-(a:E))*((b:E)+(a:E))<=2*(b:E)^2:=by
     have:(a:E)<=(b:E):=by exact_mod_cast (show a<=b by omega)
     nlinarith
   have h2:=mll h1 (by positivity:(0:E)<=4*(v:E)*(a:E)*(b:E));have hL:4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E)) = 4*(v:E)*(a:E)*(b:E)*(((b:E)-(a:E))*((b:E)+(a:E))):=by ring
   have hR:4*(v:E)*(a:E)*(b:E)*(2*(b:E)^2)=8*(v:E)*(a:E)*(b:E)^3:=by ring
   linarith
  have v0:(D:E)^5<=ξ^5:=pow_le_pow_left₀ hDR.le hξ_lo 5
  calc
   main3<=8*(v:E)*(a:E)*(b:E)^3/ξ^5 :=dlr w9 (pow_nonneg hξ_pos.le 5)
   _ <= 8*(v:E)*(a:E)*(b:E)^3/(D:E)^5 :=dll (by positivity) (pow_pos hDR 5) v0
 have w2:4*(b:E)*(H:E)/(D:E)^2 <
   (1/2:E)*((v:E)*(a:E)*(b:E)^3/(16*(D:E)^5)):=by
  have h1:4*(a:E)^3<=(a:E)*(b:E)^2:=by
   have h2a:2*(a:E)<=(b:E):=by exact_mod_cast hb_ge2a
   have hsq:4*(a:E)^2<=(b:E)^2:=by nlinarith
   calc
     4*(a:E)^3=(a:E)*(4*(a:E)^2):=by ring
     _ <= (a:E)*(b:E)^2:=mll hsq q7.le
  have h2:(D:E)^4<=22*(v:E)*(a:E)^3:=by
   have:=(div_le_div_iff₀ (by norm_num) (pow_pos hDR 4)).mp ha_lb
   linarith
  have h3:2*(D:E)^4<=11*(v:E)*(a:E)*(b:E)^2:=by nlinarith
  have h4:704*(H:E) < (D:E):=by exact_mod_cast hHD
  have h5:1408*(H:E)*(D:E)^4 < 11*(v:E)*(a:E)*(b:E)^2*(D:E):=by
   have:1408*(H:E)*(D:E)^4 < 2*(D:E)^4*(D:E):=by nlinarith [pow_pos hDR 4]
   nlinarith
  have h6:128*(H:E)*(D:E)^3 < (v:E)*(a:E)*(b:E)^2:=by
   have h5':11*(128*(H:E)*(D:E)^3)*(D:E) < 11*((v:E)*(a:E)*(b:E)^2)*(D:E):=by linarith
   nlinarith
  rw [div_lt_iff₀ (sq_pos_of_pos hDR)];have u4:(1/2:E)*((v:E)*(a:E)*(b:E)^3/(16*(D:E)^5))*(D:E)^2 = (v:E)*(a:E)*(b:E)^3/(32*(D:E)^3):=by field_simp [hDR.ne'];ring
  rw [u4,lt_div_iff₀ (by positivity)];have h7:=mul_lt_mul_of_pos_right h6 q2;linarith
 have w5:(A3:E) < 0:=by
  have h1:(A3:E)=-main3+err3:=by rw [w1];dsimp [main3];ring
  have h2:=(abs_le.mp q9).2;have u6:(0:E)<=(v:E)*(a:E)*(b:E)^3/(16*(D:E)^5):=by positivity
  linarith
 have w6:(1:E) <= |(A3:E)|:=by
  have hne:A3≠0:=by
   intro h0;rw [h0,Int.cast_zero] at w5;linarith
  have:(1:ℤ) <= |A3|:=Int.one_le_abs hne
  exact_mod_cast this
 have v3:|(A3:E)| <= 9*(v:E)*(a:E)*(b:E)^3/(D:E)^5:=by
  have h1:(A3:E)=-main3+err3:=by rw [w1];dsimp [main3];ring
  have u7:|(A3:E)| <= main3 + |err3|:=by
   rw [h1]
   calc
     |-main3+err3| <= |-main3| + |err3|:=abs_add_le _ _
     _ = main3 + |err3|:=by rw [abs_neg,aon (by dsimp [main3];positivity)]
  have v8:|err3| <= (v:E)*(a:E)*(b:E)^3/(D:E)^5:=by
   have hnn:(0:E)<=(v:E)*(a:E)*(b:E)^3/(D:E)^5:=by positivity
   have u9:(1/2:E)*((v:E)*(a:E)*(b:E)^3/(16*(D:E)^5)) = (1/32:E)*((v:E)*(a:E)*(b:E)^3/(D:E)^5):=by ring
   linarith
  have h8:8*(v:E)*(a:E)*(b:E)^3/(D:E)^5 = 8*((v:E)*(a:E)*(b:E)^3/(D:E)^5):=by ring
  have h9:9*(v:E)*(a:E)*(b:E)^3/(D:E)^5 = 9*((v:E)*(a:E)*(b:E)^3/(D:E)^5):=by ring
  linarith
 have hb3:(D:E)^5/(9*(v:E)*(a:E))<=(b:E)^3:=by
  rw [div_le_iff₀ (by positivity)]
  have:=(le_div_iff₀ (pow_pos hDR 5)).mp (w6.trans v3)
  linarith
 have hrp:=rpl (by positivity) hb3 (by norm_num:(0:E)<=1/3);rw [← rpn (b:E) 3,← rpm (ncn b)] at hrp;norm_num at hrp;exact hrp
set_option maxHeartbeats 1200000 in
lemma M9 {v H D a:ℕ} {S' Ga:Finset ℕ}
  (hv:1<=v) (hD:1<=D) (hH:1<=H) (hHD:704*H < D) (ha_pos:0 < a)
  (hS'_sub:S'⊆T3 v H D)
  (hS'_gap:∀ d1 d2:ℕ,d1∈S'->d2∈S'->d1 < d2 -> ((D:E)^4/(22*(v:E)))^(1/3:E)<=(d2:E)-(d1:E))
  (hGa_mem:∀ d∈Ga,d∈S'/\d+a∈S'/\∀ d'∈S',d < d'->d+a<=d') :
  (Ga.card:E) <= 90*(v:E)*(a:E)^3/(D:E)^4 + 180000*(H:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E)/(D:E)^(5/3:E):=by
 classical
 have hvR:(0:E) < (v:E):=by exact_mod_cast hv
 have hDR:(0:E) < (D:E):=by exact_mod_cast hD
 have hHR:(0:E) < (H:E):=by exact_mod_cast hH
 have q0:(0:E) < (a:E):=by exact_mod_cast ha_pos
 by_cases hGa:Ga.Nonempty
 ·
  let S:=T3 v H D
  have q7:∀ d∈S,∃ j m:ℕ,j∈Finset.Ioo 0 H/\v+j=d^2*m:=by
   intro d hd;rcases (mf.mp hd).2.2 with ⟨j,hj,m,hm⟩;exact ⟨j,m,hj,hm⟩
  let jOf:ℕ->ℕ:=fun d=>if h:d∈S then Classical.choose (q7 d h) else 0;let mOf:ℕ->ℕ:=fun d=>if h:d∈S then Classical.choose (Classical.choose_spec (q7 d h)) else 0
  have q4:∀ d∈S,jOf d∈Finset.Ioo 0 H/\v+jOf d=d^2*mOf d:=by
   intro d hd;simp only [jOf,mOf,hd,↓reduceDIte];exact Classical.choose_spec (Classical.choose_spec (q7 d hd))
  have o3:(1/22:E)<=(v:E)*(a:E)^3/(D:E)^4:=by
   rcases hGa with ⟨d0,hd0⟩;have u0:=hGa_mem d0 hd0;have hg:=hS'_gap d0 (d0+a) u0.1 u0.2.1 (by omega);have w4:((d0+a:ℕ):E)-(d0:E)=(a:E):=by push_cast;ring
   rw [w4] at hg;have u5:=pow_le_pow_left₀ (by positivity) hg 3;rw [← rpn _ 3,← rpm (by positivity)] at u5;norm_num at u5;rw [div_le_iff₀ (by positivity)] at u5;rw [div_le_div_iff₀ (by norm_num) (pow_pos hDR 4)];linarith
  let Ia:ℕ->ℤ:=fun d =>
   -((2*(d:ℤ)-(a:ℤ))*(mOf d:ℤ))+(2*(d:ℤ)+3*(a:ℤ))*(mOf (d+a):ℤ)
  have q3:∀ d∈Ga,
    |(Ia d:E)-(v:E)*(a:E)^3/((d:E)^2*((d:E)+(a:E))^2)| <= 7*(H:E)/(D:E):=by
   intro d hd;have hsp:=hGa_mem d hd;have hdS:d∈S:=hS'_sub hsp.1;have u7:d+a∈S:=hS'_sub hsp.2.1;have w5:D<=d:=(mfo.mp (mf.mp hdS).1).1;have e8:d+a < 2*D:=(mfo.mp (mf.mp u7).1).2
   have q1:(0:E) < (d:E):=by exact_mod_cast (show 0 < d by omega)
   have q6:(0:E) < (d:E)+(a:E):=by positivity
   have hm1:(mOf d:E)=((v:E)+(jOf d:E))/(d:E)^2:=by
    have h:(v:E)+(jOf d:E)=(d:E)^2*(mOf d:E):=by exact_mod_cast (q4 d hdS).2
    field_simp [q1.ne'];linarith
   have hm2:(mOf (d+a):E)=((v:E)+(jOf (d+a):E))/((d:E)+(a:E))^2:=by
    have h:(v:E)+(jOf (d+a):E)=((d:E)+(a:E))^2*(mOf (d+a):E):=by
     have:=(q4 (d+a) u7).2
     exact_mod_cast this
    field_simp [q6.ne'];linarith
   have w3:(Ia d:E)-(v:E)*(a:E)^3/((d:E)^2*((d:E)+(a:E))^2) = -(2*(d:E)-(a:E))*(jOf d:E)/(d:E)^2 + (2*(d:E)+3*(a:E))*(jOf (d+a):E)/((d:E)+(a:E))^2:=by
    have u3:(Ia d:E)=-(2*(d:E)-(a:E))*(mOf d:E) + (2*(d:E)+3*(a:E))*(mOf (d+a):E):=by dsimp [Ia];push_cast;ring
    rw [u3,hm1,hm2];have hid:=K0 (d:E) (a:E) q1.ne' q6.ne'
    have u4:-(2*(d:E)-(a:E))*(((v:E)+(jOf d:E))/(d:E)^2) + (2*(d:E)+3*(a:E))*(((v:E)+(jOf (d+a):E))/((d:E)+(a:E))^2) = (v:E)*(-(2*(d:E)-(a:E))/(d:E)^2 + (2*(d:E)+3*(a:E))/((d:E)+(a:E))^2) + (-(2*(d:E)-(a:E))*(jOf d:E)/(d:E)^2 + (2*(d:E)+3*(a:E))*(jOf (d+a):E)/((d:E)+(a:E))^2):=by ring
    rw [u4,hid];ring
   rw [w3];have hdD:(D:E)<=(d:E):=by exact_mod_cast w5
   have k0:(a:E)<=(d:E):=by exact_mod_cast (show a<=d by omega)
   have hj1:(jOf d:E)<=(H:E):=by exact_mod_cast (mfi.mp (q4 d hdS).1).2.le
   have hj2:(jOf (d+a):E)<=(H:E):=by exact_mod_cast (mfi.mp (q4 (d+a) u7).1).2.le
   have ht1:|-(2*(d:E)-(a:E))*(jOf d:E)/(d:E)^2| <= 2*(H:E)/(D:E):=by
    rw [abs_div,abs_mul,abs_neg,aon (by linarith),aon (ncn _),aop (sq_pos_of_pos q1)]
    calc
     (2*(d:E)-(a:E))*(jOf d:E)/(d:E)^2
        <= (2*(d:E))*(H:E)/(d:E)^2:=by
      apply dlr _ (sq_nonneg _);exact mul_le_mul (by linarith) hj1 (ncn _) (by positivity)
     _ = 2*(H:E)/(d:E):=by field_simp [q1.ne']
     _ <= 2*(H:E)/(D:E):=dll (by positivity) hDR hdD
   have ht2:|(2*(d:E)+3*(a:E))*(jOf (d+a):E)/((d:E)+(a:E))^2| <= 5*(H:E)/(D:E):=by
    rw [abs_div,abs_mul,aon (by positivity),aon (ncn _),aop (sq_pos_of_pos q6)]
    calc
     (2*(d:E)+3*(a:E))*(jOf (d+a):E)/((d:E)+(a:E))^2
        <= (5*(d:E))*(H:E)/(d:E)^2:=by
      have e1:(2*(d:E)+3*(a:E))*(jOf (d+a):E)<=(5*(d:E))*(H:E) :=mul_le_mul (by linarith) hj2 (ncn _) (by positivity);have u6:(d:E)^2<=((d:E)+(a:E))^2:=pow_le_pow_left₀ q1.le (by linarith) 2
      calc
        _ <= (5*(d:E))*(H:E)/((d:E)+(a:E))^2:=dlr e1 (by positivity)
        _ <= _:=dll (by positivity) (sq_pos_of_pos q1) u6
     _ = 5*(H:E)/(d:E):=by field_simp [q1.ne']
     _ <= 5*(H:E)/(D:E):=dll (by positivity) hDR hdD
   calc
    _ <= |-(2*(d:E)-(a:E))*(jOf d:E)/(d:E)^2| +
      |(2*(d:E)+3*(a:E))*(jOf (d+a):E)/((d:E)+(a:E))^2|:=abs_add_le _ _
    _ <= 2*(H:E)/(D:E)+5*(H:E)/(D:E):=add_le_add ht1 ht2
    _ = 7*(H:E)/(D:E):=by ring
  let R_set:Finset ℤ:=Ga.image Ia
  have v9:(R_set.card:E)<=45*(v:E)*(a:E)^3/(D:E)^4:=by
   have hsub:R_set⊆Finset.Icc 0 (⌊(v:E)*(a:E)^3/(D:E)^4⌋+1):=by
    intro r hr;rcases mim.mp hr with ⟨d,hd,rfl⟩;have o1:=q3 d hd;have k2:7*(H:E)/(D:E) < 1:=by rw [div_lt_one hDR];exact_mod_cast (show 7*H < D by omega)
    have hdS:d∈S:=hS'_sub (hGa_mem d hd).1;have w5:(D:E)<=(d:E):=by exact_mod_cast (mfo.mp (mf.mp hdS).1).1
    have z6:0<=(v:E)*(a:E)^3/((d:E)^2*((d:E)+(a:E))^2):=by positivity
    have z7:(v:E)*(a:E)^3/((d:E)^2*((d:E)+(a:E))^2) <= (v:E)*(a:E)^3/(D:E)^4:=by
     have u6:(D:E)^4<=(d:E)^2*((d:E)+(a:E))^2:=by
      have h1:(D:E)^2<=(d:E)^2:=pow_le_pow_left₀ hDR.le w5 2;have h2:(D:E)^2<=((d:E)+(a:E))^2:=pow_le_pow_left₀ hDR.le (by linarith) 2
      calc
        (D:E)^4=(D:E)^2*(D:E)^2:=by ring
        _ <= (d:E)^2*((d:E)+(a:E))^2:=mul_le_mul h1 h2 (by positivity) (by positivity)
     exact dll (by positivity) (pow_pos hDR 4) u6
    have z8:(-1:E) < (Ia d:E):=by linarith [(abs_le.mp o1).1]
    have j8:(Ia d:E) < (v:E)*(a:E)^3/(D:E)^4+1:=by linarith [(abs_le.mp o1).2]
    refine mfc.mpr ⟨?_,?_⟩
    ·
     have:(-1:ℤ) < Ia d:=by exact_mod_cast z8
     omega
    ·
     have hfl:=Int.lt_floor_add_one ((v:E)*(a:E)^3/(D:E)^4);have hlt:(Ia d:E) < ((⌊(v:E)*(a:E)^3/(D:E)^4⌋+2:ℤ):E):=by push_cast;linarith
     have:Ia d < ⌊(v:E)*(a:E)^3/(D:E)^4⌋+2:=by exact_mod_cast hlt
     omega
   have h1:R_set.card<=(Finset.Icc (0:ℤ) (⌊(v:E)*(a:E)^3/(D:E)^4⌋+1)).card :=clc hsub;rw [Int.card_Icc] at h1;have e4:(0:ℤ)<=⌊(v:E)*(a:E)^3/(D:E)^4⌋ :=Int.floor_nonneg.mpr (by positivity)
   have u3:(R_set.card:E)<=(⌊(v:E)*(a:E)^3/(D:E)^4⌋:E)+2:=by
    have h2:(R_set.card:ℤ)<=⌊(v:E)*(a:E)^3/(D:E)^4⌋+2:=by omega
    exact_mod_cast h2
   have e5:(⌊(v:E)*(a:E)^3/(D:E)^4⌋:E)<=(v:E)*(a:E)^3/(D:E)^4 :=Int.floor_le _;have h45:45*(v:E)*(a:E)^3/(D:E)^4 = 45*((v:E)*(a:E)^3/(D:E)^4):=by ring
   linarith
  have v4:∀ r0∈R_set,((Ga.filter (fun d=>Ia d=r0)).card:E) <= 2+4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E)):=by
   intro r0 _;let F:=Ga.filter (fun d=>Ia d=r0);let k:=F.card
   by_cases hk:k<=2
   ·
    have:(F.card:E)<=2:=by exact_mod_cast hk
    linarith [show (0:E)<=4000*(H:E)*(D:E)^(7/3:E) / ((v:E)^(2/3:E)*(a:E)^(8/3:E)) by positivity]
   ·
    let fEmb:=F.orderEmbOfFin rfl
    have v0:(fEmb ⟨k-1,by omega⟩:E)-(fEmb ⟨0,by omega⟩:E) <= 896*(H:E)*(D:E)^4/((v:E)*(a:E)^3):=by
     set d1:=fEmb ⟨0,by omega⟩;set d2:=fEmb ⟨k-1,by omega⟩;have u2:d1∈F:=oem F rfl _;have u1:d2∈F:=oem F rfl _;have w6:d1∈Ga:=(mf.mp u2).1;have q5:d2∈Ga:=(mf.mp u1).1
     have k1:(Ia d1:E)=(Ia d2:E):=by rw [(mf.mp u2).2,(mf.mp u1).2]
     have u9:d1 < d2:=fEmb.strictMono (by show 0 < k-1;omega);have o0:=q3 d1 w6;have z9:=q3 d2 q5
     have q8:(v:E)*(a:E)^3 * (1/((d1:E)^2*((d1:E)+(a:E))^2) -
         1/((d2:E)^2*((d2:E)+(a:E))^2))<=14*(H:E)/(D:E):=by
      have h1:=(abs_le.mp o0).1;have h2:=(abs_le.mp z9).2
      have j9:(v:E)*(a:E)^3 * (1/((d1:E)^2*((d1:E)+(a:E))^2) -
           1/((d2:E)^2*((d2:E)+(a:E))^2)) =
          (v:E)*(a:E)^3/((d1:E)^2*((d1:E)+(a:E))^2) -
          (v:E)*(a:E)^3/((d2:E)^2*((d2:E)+(a:E))^2):=by ring
      have h14:14*(H:E)/(D:E)=2*(7*(H:E)/(D:E)):=by ring
      linarith
     have z0:(D:E)<=(d1:E):=by exact_mod_cast (mfo.mp (mf.mp (hS'_sub (hGa_mem d1 w6).1)).1).1
     have u8:(D:E)<=(d2:E):=by exact_mod_cast (mfo.mp (mf.mp (hS'_sub (hGa_mem d2 q5).1)).1).1
     have v7:(0:E) < (d1:E):=ltl hDR z0;have v6:(0:E) < (d2:E):=ltl hDR u8;have o8:(d1:E)+(a:E)<=2*(D:E):=by exact_mod_cast (mfo.mp (mf.mp (hS'_sub (hGa_mem d1 w6).2.1)).1).2.le
     have o7:(d2:E)+(a:E)<=2*(D:E):=by exact_mod_cast (mfo.mp (mf.mp (hS'_sub (hGa_mem d2 q5).2.1)).1).2.le
     have j0:(d1:E)<=2*(D:E):=by linarith
     have e9:(d2:E)<=2*(D:E):=by linarith
     have z1:0 < (d2:E)-(d1:E):=sub_pos.mpr (by exact_mod_cast u9)
     have v3:((d2:E)-(d1:E))/(64*(D:E)^5) <= 1/((d1:E)^2*((d1:E)+(a:E))^2) -
        1/((d2:E)^2*((d2:E)+(a:E))^2):=by
      have hrw:1/((d1:E)^2*((d1:E)+(a:E))^2) -
          1/((d2:E)^2*((d2:E)+(a:E))^2) =
          ((d2:E)-(d1:E))*((d2:E)+(d1:E)+(a:E)) *
          ((d2:E)*((d2:E)+(a:E))+(d1:E)*((d1:E)+(a:E))) /
          (((d1:E)^2*((d1:E)+(a:E))^2)*((d2:E)^2*((d2:E)+(a:E))^2)):=by
        field_simp [v7.ne',v6.ne',(by positivity:(d1:E)+(a:E)≠0),(by positivity:(d2:E)+(a:E)≠0)];ring
      rw [hrw]
      have v2:4*(D:E)^3*((d2:E)-(d1:E)) <= ((d2:E)-(d1:E))*((d2:E)+(d1:E)+(a:E)) * ((d2:E)*((d2:E)+(a:E))+(d1:E)*((d1:E)+(a:E))):=by
        have h1:2*(D:E)<=(d2:E)+(d1:E)+(a:E):=by linarith
        have h2:2*(D:E)^2<=(d2:E)*((d2:E)+(a:E))+(d1:E)*((d1:E)+(a:E)):=by nlinarith
        have h3:4*(D:E)^3<=((d2:E)+(d1:E)+(a:E)) * ((d2:E)*((d2:E)+(a:E))+(d1:E)*((d1:E)+(a:E))):=by
          calc
            4*(D:E)^3=(2*(D:E))*(2*(D:E)^2):=by ring
            _ <= _:=mul_le_mul h1 h2 (by positivity) (by positivity)
        nlinarith
      have v5:((d1:E)^2*((d1:E)+(a:E))^2) * ((d2:E)^2*((d2:E)+(a:E))^2)<=256*(D:E)^8:=by
        have h1:(d1:E)^2<=4*(D:E)^2:=by nlinarith
        have h2:((d1:E)+(a:E))^2<=4*(D:E)^2:=by nlinarith
        have h3:(d2:E)^2<=4*(D:E)^2:=by nlinarith
        have h4:((d2:E)+(a:E))^2<=4*(D:E)^2:=by nlinarith
        have h12:(d1:E)^2*((d1:E)+(a:E))^2<=16*(D:E)^4:=by
          calc
            _ <= (4*(D:E)^2)*(4*(D:E)^2):=mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = 16*(D:E)^4:=by ring
        have h34:(d2:E)^2*((d2:E)+(a:E))^2<=16*(D:E)^4:=by
          calc
            _ <= (4*(D:E)^2)*(4*(D:E)^2):=mul_le_mul h3 h4 (by positivity) (by positivity)
            _ = 16*(D:E)^4:=by ring
        calc
          _ <= (16*(D:E)^4)*(16*(D:E)^4):=mul_le_mul h12 h34 (by positivity) (by positivity)
          _ = 256*(D:E)^8:=by ring
      calc
        ((d2:E)-(d1:E))/(64*(D:E)^5)
            = 4*(D:E)^3*((d2:E)-(d1:E))/(256*(D:E)^8):=by
          field_simp [hDR.ne'];ring
        _ <= ((d2:E)-(d1:E))*((d2:E)+(d1:E)+(a:E)) * ((d2:E)*((d2:E)+(a:E))+(d1:E)*((d1:E)+(a:E))) / (256*(D:E)^8):=dlr v2 (by positivity)
        _ <= _:=dll (by positivity) (by positivity) v5
     have o2:(v:E)*(a:E)^3*(((d2:E)-(d1:E))/(64*(D:E)^5)) <= 14*(H:E)/(D:E) :=(mll v3 (by positivity)).trans q8
     rw [le_div_iff₀ (by positivity)];have h1:=(le_div_iff₀ hDR).mp o2;have h2:(v:E)*(a:E)^3*(((d2:E)-(d1:E))/(64*(D:E)^5))*(D:E) = ((d2:E)-(d1:E))*((v:E)*(a:E)^3)/(64*(D:E)^4):=by field_simp [hDR.ne']
     rw [h2,div_le_iff₀ (by positivity)] at h1;linarith
    have w9:∀ i:ℕ,(hi:i+2 < k) -> ((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E) <= (fEmb ⟨i+2,hi⟩:E)-(fEmb ⟨i,by omega⟩:E):=by
     intro i hi;set d0:=fEmb ⟨i,by omega⟩;set d_mid:=fEmb ⟨i+1,by omega⟩;set d2:=fEmb ⟨i+2,hi⟩;have w7:d0∈Ga:=(mf.mp (oem F rfl ⟨i,by omega⟩)).1
     have w0:d_mid∈Ga:=(mf.mp (oem F rfl ⟨i+1,by omega⟩)).1;have q5:d2∈Ga:=(mf.mp (oem F rfl ⟨i+2,hi⟩)).1;have h0m:d0 < d_mid:=fEmb.strictMono (by show i < i+1;omega)
     have hm2:d_mid < d2:=fEmb.strictMono (by show i+1 < i+2;omega);have j4:d0+a<=d_mid:=(hGa_mem d0 w7).2.2 d_mid (hGa_mem d_mid w0).1 h0m;have e2:d_mid+a<=d2:=(hGa_mem d_mid w0).2.2 d2 (hGa_mem d2 q5).1 hm2;set b:ℕ:=d2-d0
     have v8:2*a<=b:=by omega
     have q9:d2=d0+b:=by omega
     have j5:=G7 hv hD hH hHD ha_pos v8 o3
      (hS'_sub (hGa_mem d0 w7).1) (hS'_sub (hGa_mem d0 w7).2.1)
      (q9 ▸ hS'_sub (hGa_mem d2 q5).1) (q9 ▸ hS'_sub (hGa_mem d2 q5).2.1)
     have w4:(d2:E)-(d0:E)=(b:E):=by rw [q9];push_cast;ring
     rwa [w4]
    let q2:ℕ:=(k-1)/2
    have v1:(q2:E)*((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E) <= 896*(H:E)*(D:E)^4/((v:E)*(a:E)^3):=by
     let fStep:ℕ->E:=fun j =>
      if h:2*(j+1) < k then
        (fEmb ⟨2*(j+1),h⟩:E)-(fEmb ⟨2*j,by omega⟩:E)
      else 0
     have z3:∑ j∈rg q2,fStep j = (fEmb ⟨2*q2,by dsimp [q2,k];omega⟩:E)-(fEmb ⟨0,by omega⟩:E):=by
      have e3:∀ n:ℕ,(hn:n<=q2) -> ∑ j∈rg n,fStep j = (fEmb ⟨2*n,by dsimp [q2,k] at *;omega⟩:E)-(fEmb ⟨0,by omega⟩:E):=by
        intro n hn;induction n with
        | zero=>simp
        | succ n ih =>
          rw [sum_range_succ,ih (by omega)];have hn':2*(n+1) < k:=by dsimp [q2,k] at hn ⊢;omega
          simp only [fStep,hn',↓reduceDIte];ring
      exact e3 q2 le_rfl
     have w2:(fEmb ⟨2*q2,by dsimp [q2,k];omega⟩:E)-(fEmb ⟨0,by omega⟩:E) <= (fEmb ⟨k-1,by omega⟩:E)-(fEmb ⟨0,by omega⟩:E):=by
      have:fEmb ⟨2*q2,by dsimp [q2,k];omega⟩<=fEmb ⟨k-1,by omega⟩ :=fEmb.monotone (by show 2*q2<=k-1;dsimp [q2,k];omega)
      linarith [show (fEmb ⟨2*q2,by dsimp [q2,k];omega⟩:E)<=(fEmb ⟨k-1,by omega⟩:E) by exact_mod_cast this]
     calc
      (q2:E)*((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E)
          = ∑ _j∈rg q2,((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E):=by simp
      _ <= ∑ j∈rg q2,fStep j:=by
        apply sls;intro j hj;have hj':=mrg.mp hj;have hlt:2*(j+1) < k:=by dsimp [q2,k] at hj' ⊢;omega
        have h:=w9 (2*j) (by omega)
        have heq:fStep j=(fEmb ⟨2*j+2,by omega⟩:E)-(fEmb ⟨2*j,by omega⟩:E):=by
          simp only [fStep,hlt,↓reduceDIte];have e6:(⟨2*(j+1),hlt⟩:Fin k)=⟨2*j+2,by omega⟩:=Fin.ext (by dsimp;omega);rw [e6]
        rw [heq];exact h
      _ = (fEmb ⟨2*q2,by dsimp [q2,k];omega⟩:E)-(fEmb ⟨0,by omega⟩:E):=z3
      _ <= (fEmb ⟨k-1,by omega⟩:E)-(fEmb ⟨0,by omega⟩:E):=w2
      _ <= 896*(H:E)*(D:E)^4/((v:E)*(a:E)^3):=v0
    have w1:0 < ((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E) :=rpow_pos_of_pos (by positivity) _;have e0:(q2:E)<=(896*(H:E)*(D:E)^4/((v:E)*(a:E)^3)) / ((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E) :=(le_div_iff₀ w1).mpr v1
    have j6:(896*(H:E)*(D:E)^4/((v:E)*(a:E)^3)) / ((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E) <= 2000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E)):=by
     rw [div_rpow (by positivity) (by positivity),mul_rpow (by positivity) q0.le,mul_rpow (by norm_num) hvR.le,← rpn (D:E) 5,← rpm hDR.le,Nat.cast_ofNat]
     have h9:(9:E)^(1/3:E)<=2000/896:=by
      have hle:(9:E)<=(2000/896:E)^3:=by norm_num
      have hrp:=rpl (by norm_num) hle (by norm_num:(0:E)<=1/3);rw [← rpn (2000/896:E) 3,← rpm (by norm_num)] at hrp;norm_num at hrp ⊢;exact hrp
     have o6:(D:E)^4/(D:E)^((5:E)*(1/3:E))=(D:E)^(7/3:E):=by
      rw [div_eq_mul_inv,← rpn (D:E) 4,← rpow_neg hDR.le,← rpa hDR];norm_num
     have z2:(v:E)^(1/3:E)/(v:E)=1/(v:E)^(2/3:E):=by
      rw [div_eq_mul_inv]
      conv_rhs=>rw [one_div,← rpow_neg hvR.le]
      conv_lhs=>arg 2;arg 1;rw [← rpow_one (v:E)]
      rw [← rpow_neg hvR.le,← rpa hvR];norm_num
     have o4:(a:E)^(1/3:E)/(a:E)^3=1/(a:E)^(8/3:E):=by
      rw [div_eq_mul_inv,← rpn (a:E) 3,← rpow_neg q0.le,← rpa q0]
      conv_rhs=>rw [one_div,← rpow_neg q0.le]
      norm_num
     have hre:(896*(H:E)*(D:E)^4/((v:E)*(a:E)^3)) / ((D:E)^((5:E)*(1/3:E))/((9:E)^(1/3:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E))) = (896*(9:E)^(1/3:E))*(H:E)*((D:E)^4/(D:E)^((5:E)*(1/3:E))) * ((v:E)^(1/3:E)/(v:E))*((a:E)^(1/3:E)/(a:E)^3):=by
      field_simp [hvR.ne',q0.ne',(rpow_pos_of_pos hDR ((5:E)*(1/3:E))).ne',(rpow_pos_of_pos (by norm_num:(0:E) < 9) (1/3:E)).ne',(rpow_pos_of_pos hvR (1/3:E)).ne',(rpow_pos_of_pos q0 (1/3:E)).ne']
     rw [hre,o6,z2,o4];have j3:896*(9:E)^(1/3:E)<=2000:=by linarith
     have e7:(H:E)*(D:E)^(7/3:E)*(1/(v:E)^(2/3:E))*(1/(a:E)^(8/3:E)) = (H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E)):=by ring
     calc
      896*(9:E)^(1/3:E)*(H:E)*(D:E)^(7/3:E) * (1/(v:E)^(2/3:E))*(1/(a:E)^(8/3:E))
          = (896*(9:E)^(1/3:E)) * ((H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))):=by
        rw [← e7];ring
      _ <= 2000*((H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))) :=mlr j3 (by positivity)
      _ = _:=by ring
    have j7:(F.card:E)<=2*(q2:E)+2:=by
     have:k<=2*q2+2:=by dsimp [q2,k];omega
     exact_mod_cast this
    have h2k:2*(2000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))) = 4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E)):=by ring
    linarith
  have w8:Ga.card=∑ r0∈R_set,(Ga.filter (fun d=>Ia d=r0)).card:=by
   rw [← card_biUnion]
   ·
    congr 1;ext d;simp only [mbu,mf,R_set,mim];constructor
    · intro hd;exact ⟨Ia d,⟨d,hd,rfl⟩,hd,rfl⟩
    · rintro ⟨_,_,hd,_⟩;exact hd
   ·
    intro r1 _ r2 _ hne;dsimp only [Function.onFun];rw [djl];intro d h1 h2;exact hne ((mf.mp h1).2.symm.trans (mf.mp h2).2)
  have o5:(Ga.card:E)<=(R_set.card:E) * (2+4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))):=by
   rw [w8,Nat.cast_sum]
   calc
    _ <= ∑ _r0∈R_set,(2+4000*(H:E)*(D:E)^(7/3:E) / ((v:E)^(2/3:E)*(a:E)^(8/3:E))):=sls v4
    _ = _:=by simp only [sum_const,nsmul_eq_mul]
  have z4:(R_set.card:E) * (2+4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))) <= (45*(v:E)*(a:E)^3/(D:E)^4) * (2+4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))) :=mlr v9 (by positivity)
  have z5:(45*(v:E)*(a:E)^3/(D:E)^4) * (2+4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))) = 90*(v:E)*(a:E)^3/(D:E)^4 + 180000*(H:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E)/(D:E)^(5/3:E):=by
   have o9:(v:E)/(v:E)^(2/3:E)=(v:E)^(1/3:E):=by
    rw [div_eq_mul_inv,← rpow_neg hvR.le]
    conv_lhs=>arg 1;rw [← rpow_one (v:E)]
    rw [← rpa hvR];norm_num
   have j1:(a:E)^3/(a:E)^(8/3:E)=(a:E)^(1/3:E):=by
    rw [div_eq_mul_inv,← rpn (a:E) 3,← rpow_neg q0.le,← rpa q0];norm_num
   have j2:(D:E)^(7/3:E)/(D:E)^4=1/(D:E)^(5/3:E):=by
    rw [div_eq_mul_inv,one_div,← rpn (D:E) 4,← rpow_neg hDR.le,← rpow_neg hDR.le,← rpa hDR];norm_num
   have h1:(45*(v:E)*(a:E)^3/(D:E)^4) * (4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))) = 180000*(H:E)*((v:E)/(v:E)^(2/3:E))*((a:E)^3/(a:E)^(8/3:E)) * ((D:E)^(7/3:E)/(D:E)^4):=by ring
   calc
    _ = 90*(v:E)*(a:E)^3/(D:E)^4 + (45*(v:E)*(a:E)^3/(D:E)^4) * (4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))):=by ring
    _ = 90*(v:E)*(a:E)^3/(D:E)^4 + 180000*(H:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E)*(1/(D:E)^(5/3:E)):=by rw [h1,o9,j1,j2]
    _ = _:=by ring
  linarith
 ·
  rw [Finset.not_nonempty_iff_eq_empty.mp hGa,Finset.card_empty,Nat.cast_zero];positivity
lemma M6 {v H D:ℕ} {U:E} (hv:1<=v) (hD:1<=D) (hH:1<=H)
  (hU:1<=U) (hHD:704*H < D) (hHD2:256*H*D^2 < 3*v) :
  ((T3 v H D).card:E) <= 2*(H:E)/U + 4000*(v:E)*U^4/(H:E)^4 + 4*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E))+4:=by
 classical
 let S:=T3 v H D;let t:=S.card;have hvR:(0:E) < (v:E):=by exact_mod_cast hv
 have hDR:(0:E) < (D:E):=by exact_mod_cast hD
 have hHR:(0:E) < (H:E):=by exact_mod_cast hH
 by_cases ht:t<=4
 ·
  have:(S.card:E)<=4:=by exact_mod_cast ht
  linarith [show (0:E)<=2*(H:E)/U+4000*(v:E)*U^4/(H:E)^4 + 4*10^5*(v:E)^(1/3:E)*U^(4/3:E) / ((H:E)^(1/3:E)*(D:E)^(1/3:E)) by positivity]
 ·
  let emb:=S.orderEmbOfFin rfl;let t':ℕ:=(t+1)/2;let S':Finset ℕ:=(rg t').image (fun k=>if h:2*k < t then emb ⟨2*k,h⟩ else 0)
  have q0:S'.card=t':=by
   rw [Finset.card_image_of_injOn]
   · exact card_range t'
   ·
    intro a ha b hb heq;have ha':2*a < t:=by have:=mrg.mp ha;dsimp [t'] at this;omega
    have hb':2*b < t:=by have:=mrg.mp hb;dsimp [t'] at this;omega
    simp only [ha',hb',↓reduceDIte] at heq
    have:=emb.injective heq
    simp at this;omega
  have hS_le_2S':S.card<=2*S'.card:=by rw [q0];dsimp [t',t];omega
  have q3:S'⊆S:=by
   intro d hd;rcases mim.mp hd with ⟨k,hk,rfl⟩;have hk':2*k < t:=by have:=mrg.mp hk;dsimp [t'] at this;omega
   simp only [hk',↓reduceDIte];exact oem S rfl _
  have w0:∀ d1 d2:ℕ,d1∈S'->d2∈S'->d1 < d2 -> ((D:E)^4/(22*(v:E)))^(1/3:E)<=((d2:E)-(d1:E)):=by
   intro d1 d2 hd1 hd2 hlt;rcases mim.mp hd1 with ⟨k1,hk1,rfl⟩;rcases mim.mp hd2 with ⟨k2,hk2,rfl⟩;have hk1':2*k1 < t:=by have:=mrg.mp hk1;dsimp [t'] at this;omega
   have hk2':2*k2 < t:=by have:=mrg.mp hk2;dsimp [t'] at this;omega
   simp only [hk1',hk2',↓reduceDIte] at hlt ⊢
   have u6:k1 < k2:=by
    by_contra hge
    have:emb ⟨2*k2,hk2'⟩<=emb ⟨2*k1,hk1'⟩:=emb.monotone (by show 2*k2<=2*k1;omega)
    omega
   exact G8 (emb ⟨2*k1,hk1'⟩) (emb ⟨2*k1+1,by omega⟩) (emb ⟨2*k2,hk2'⟩)
    hv hD hH hHD2
    (oem S rfl _) (oem S rfl _) (oem S rfl _)
    (emb.strictMono (by show 2*k1 < 2*k1+1;omega))
    (emb.strictMono (by show 2*k1+1 < 2*k2;omega))
  let emb':=S'.orderEmbOfFin q0;let A_max:E:=(D:E)*U/(H:E)
  let bigIdx:=(rg (t'-1)).filter (fun i =>
   if h:i+1 < t' then A_max < ((emb' ⟨i+1,h⟩-emb' ⟨i,by omega⟩:ℕ):E) else False)
  let smallIdx:=(rg (t'-1)).filter (fun i =>
   if h:i+1 < t' then ((emb' ⟨i+1,h⟩-emb' ⟨i,by omega⟩:ℕ):E)<=A_max else False)
  have w4:t'-1=bigIdx.card+smallIdx.card:=by
   have h:=(Finset.card_filter_add_card_filter_not (s:=rg (t'-1))
    (p:=fun i=>if h:i+1 < t' then A_max < ((emb' ⟨i+1,h⟩-emb' ⟨i,by omega⟩:ℕ):E) else False)).symm
   rw [card_range] at h;rw [h];congr 1;apply congrArg Finset.card;ext i;simp only [mf,mrg,smallIdx];constructor <;> rintro ⟨hi,hp⟩ <;> refine ⟨hi,?_⟩
   · simp only [show i+1 < t' by omega,↓reduceDIte] at hp ⊢;linarith
   · simp only [show i+1 < t' by omega,↓reduceDIte] at hp ⊢;linarith
  have v5:(bigIdx.card:E)<=(H:E)/U:=by
   have q4:0 < A_max:=by positivity
   have q5:(bigIdx.card:E)*A_max<=(D:E):=by
    let stepDiff:ℕ->E:=fun i =>
     if h:i+1 < t' then (emb' ⟨i+1,h⟩:E)-(emb' ⟨i,by omega⟩:E) else 0
    have w9:∑ i∈rg (t'-1),stepDiff i = (emb' ⟨t'-1,by omega⟩:E)-(emb' ⟨0,by omega⟩:E):=by
     have v6:∀ k:ℕ,(hk:k<=t'-1) -> ∑ i∈rg k,stepDiff i = (emb' ⟨k,by omega⟩:E)-(emb' ⟨0,by omega⟩:E):=by
      intro k hk;induction k with
      | zero=>simp
      | succ k ih =>
       rw [sum_range_succ,ih (by omega)];have hk':k+1 < t':=by omega
       simp only [stepDiff,hk',↓reduceDIte];ring
     exact v6 (t'-1) le_rfl
    have v0:(emb' ⟨t'-1,by omega⟩:E)-(emb' ⟨0,by omega⟩:E)<=(D:E):=by
     have hhi:=(mfo.mp (mf.mp (q3 (oem S' q0 ⟨t'-1,by omega⟩))).1).2;have hlo:=(mfo.mp (mf.mp (q3 (oem S' q0 ⟨0,by omega⟩))).1).1
     have u7:(emb' ⟨t'-1,by omega⟩:E)<=2*(D:E):=by exact_mod_cast hhi.le
     have u5:(D:E)<=(emb' ⟨0,by omega⟩:E):=by exact_mod_cast hlo
     linarith
    calc
     (bigIdx.card:E)*A_max=∑ _i∈bigIdx,A_max:=by simp
     _ <= ∑ i∈bigIdx,stepDiff i:=by
      apply sls;intro i hi;have hfl:=mf.mp hi;have q1:i+1 < t':=by have:=mrg.mp hfl.1;omega
      have hlt:A_max < ((emb' ⟨i+1,q1⟩-emb' ⟨i,by omega⟩:ℕ):E):=by simpa [q1] using hfl.2
      have v2:emb' ⟨i,by omega⟩<=emb' ⟨i+1,q1⟩:=emb'.monotone (by show i<=i+1;omega);rw [Nat.cast_sub v2] at hlt;simpa [stepDiff,q1] using hlt.le
     _ <= ∑ i∈rg (t'-1),stepDiff i:=by
      apply Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _);intro i _ _;dsimp [stepDiff];split_ifs with h
      ·
       have:emb' ⟨i,by omega⟩<=emb' ⟨i+1,h⟩:=emb'.monotone (by show i<=i+1;omega)
       linarith [show (emb' ⟨i,by omega⟩:E)<=(emb' ⟨i+1,h⟩:E) by exact_mod_cast this]
      · rfl
     _ <= (D:E):=w9 ▸ v0
   have h1:(bigIdx.card:E)<=(D:E)/A_max:=(le_div_iff₀ q4).mpr q5;have h2:(D:E)/A_max=(H:E)/U:=by dsimp [A_max];field_simp [hHR.ne',(by linarith:U≠0),hDR.ne']
   linarith
  let gapOf:ℕ->ℕ:=fun i=>if h:i+1 < t' then emb' ⟨i+1,h⟩-emb' ⟨i,by omega⟩ else 0;let A_nat:ℕ:=⌊A_max⌋₊
  let G:ℕ->Finset ℕ:=fun a =>
   (smallIdx.filter (fun i=>gapOf i=a)).image (fun i=>if h:i < t' then emb' ⟨i,h⟩ else 0)
  have w3:(smallIdx.card:E)<=∑ a∈Finset.Icc 1 A_nat,((G a).card:E):=by
   have v1:smallIdx.card=∑ a∈Finset.Icc 1 A_nat,(smallIdx.filter (fun i=>gapOf i=a)).card:=by
    rw [← card_biUnion]
    ·
     congr 1;ext i;simp only [mbu,mf,mfc];constructor
     ·
      intro hi;have hfl:=mf.mp hi;have q1:i+1 < t':=by have:=mrg.mp hfl.1;omega
      have q7:1<=gapOf i:=by
       simp only [gapOf,q1,↓reduceDIte]
       have:=emb'.strictMono (show (⟨i,by omega⟩:Fin t') < ⟨i+1,q1⟩ by simp)
       omega
      have w5:gapOf i<=A_nat:=by
       have hle:(gapOf i:E)<=A_max:=by simpa [gapOf,q1] using hfl.2
       exact Nat.le_floor hle
      exact ⟨gapOf i,⟨q7,w5⟩,hi,rfl⟩
     · rintro ⟨_,_,hi,_⟩;exact hi
    ·
     intro a _ b _ hab;dsimp only [Function.onFun];rw [djl];intro i hi1 hi2;exact hab ((mf.mp hi1).2.symm.trans (mf.mp hi2).2)
   have q9:∀ a,(G a).card=(smallIdx.filter (fun i=>gapOf i=a)).card:=by
    intro a;apply Finset.card_image_of_injOn;intro i1 hi1 i2 hi2 heq
    have h1:i1 < t':=by
     have:=mrg.mp (mf.mp (mf.mp hi1).1).1;omega
    have h2:i2 < t':=by
     have:=mrg.mp (mf.mp (mf.mp hi2).1).1;omega
    simp only [h1,h2,↓reduceDIte] at heq
    have:=emb'.injective heq;simpa using this
   rw [v1,Nat.cast_sum];apply sls;intro a _;rw [q9 a]
  have q6:∀ a∈Finset.Icc 1 A_nat,((G a).card:E) <= 90*(v:E)*(a:E)^3/(D:E)^4 + 180000*(H:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E)/(D:E)^(5/3:E):=by
   intro a ha;have w6:0 < a:=(mfc.mp ha).1
   have w1:∀ d∈G a,d∈S'/\d+a∈S' /\ ∀ d'∈S',d < d'->d+a<=d':=by
    intro d hd;rcases mim.mp hd with ⟨i,hi,rfl⟩;have v3:=mf.mp hi;have v7:=mf.mp v3.1;have q1:i+1 < t':=by have:=mrg.mp v7.1;omega
    have hi_lt':i < t':=by omega
    have hga:emb' ⟨i+1,q1⟩-emb' ⟨i,hi_lt'⟩=a:=by simpa [gapOf,q1] using v3.2
    have hlt:emb' ⟨i,hi_lt'⟩ < emb' ⟨i+1,q1⟩:=emb'.strictMono (by show i < i+1;omega);have v8:emb' ⟨i,hi_lt'⟩+a=emb' ⟨i+1,q1⟩:=by omega
    simp only [hi_lt',↓reduceDIte];refine ⟨oem S' q0 _,v8 ▸ oem S' q0 _,?_⟩;intro d' hd' hgt;have q8:d'∈Set.range emb':=by rw [Finset.range_orderEmbOfFin];exact hd'
    rcases q8 with ⟨k,rfl⟩
    have hik:i < k.1:=by
     by_contra hle;have:=emb'.monotone (show k<=⟨i,hi_lt'⟩ by show k.1<=i;omega);omega
    have u4:emb' ⟨i+1,q1⟩<=emb' k:=emb'.monotone (by show i+1<=k.1;omega);omega
   exact M9 hv hD hH hHD w6 q3 w0 w1
  have q2:(A_nat:E)<=A_max:=Nat.floor_le (by positivity)
  have w8:(smallIdx.card:E) <= 2000*(v:E)*U^4/(H:E)^4 + 2*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)):=by
   have h1:∑ a∈Finset.Icc 1 A_nat,((G a).card:E) <= (∑ a∈Finset.Icc 1 A_nat,(90*(v:E)*(a:E)^3/(D:E)^4)) + (∑ a∈Finset.Icc 1 A_nat,(180000*(H:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E)/(D:E)^(5/3:E))):=by
    rw [← sum_add_distrib];exact sls q6
   have u3:∑ a∈Finset.Icc 1 A_nat,(90*(v:E)*(a:E)^3/(D:E)^4) <= 2000*(v:E)*U^4/(H:E)^4:=by
    calc
     _ <= ∑ _a∈Finset.Icc 1 A_nat,(90*(v:E)*A_max^3/(D:E)^4):=by
      apply sls;intro a ha;have w2:(a:E)<=A_max:=ltr (by exact_mod_cast (mfc.mp ha).2) q2;gcongr
     _ = ((Finset.Icc 1 A_nat).card:E)*(90*(v:E)*A_max^3/(D:E)^4):=by simp
     _ <= A_max*(90*(v:E)*A_max^3/(D:E)^4):=by
      rw [Nat.card_Icc];simp only [Nat.add_sub_cancel];exact mlr q2 (by positivity)
     _ = 90*(v:E)*U^4/(H:E)^4:=by dsimp [A_max];field_simp [hDR.ne',hHR.ne']
     _ <= 2000*(v:E)*U^4/(H:E)^4:=by
      have h90:90*(v:E)*U^4/(H:E)^4=90*((v:E)*U^4/(H:E)^4):=by ring
      have h2k:2000*(v:E)*U^4/(H:E)^4=2000*((v:E)*U^4/(H:E)^4):=by ring
      have:0<=(v:E)*U^4/(H:E)^4:=by positivity
      linarith
   have u2:∑ a∈Finset.Icc 1 A_nat,(180000*(H:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E)/(D:E)^(5/3:E)) <= 2*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)):=by
    calc
     _ <= ∑ _a∈Finset.Icc 1 A_nat,(180000*(H:E)*(v:E)^(1/3:E)*A_max^(1/3:E)/(D:E)^(5/3:E)):=by
      apply sls;intro a ha;have w2:(a:E)<=A_max:=ltr (by exact_mod_cast (mfc.mp ha).2) q2;have hrp:(a:E)^(1/3:E)<=A_max^(1/3:E) :=rpl (ncn a) w2 (by norm_num);gcongr
     _ = ((Finset.Icc 1 A_nat).card:E) * (180000*(H:E)*(v:E)^(1/3:E)*A_max^(1/3:E)/(D:E)^(5/3:E)):=by simp
     _ <= A_max*(180000*(H:E)*(v:E)^(1/3:E)*A_max^(1/3:E)/(D:E)^(5/3:E)):=by
      rw [Nat.card_Icc];simp only [Nat.add_sub_cancel];exact mlr q2 (by positivity)
     _ = 180000*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)):=by
      have q4:0 < A_max:=by positivity
      have u1:A_max*A_max^(1/3:E)=A_max^(4/3:E):=by
       conv_lhs=>arg 1;rw [← rpow_one A_max]
       rw [← rpa q4];norm_num
      have w7:A_max^(4/3:E) = (D:E)^(4/3:E)*U^(4/3:E)/(H:E)^(4/3:E):=by
       dsimp [A_max];rw [div_rpow (by positivity) hHR.le,mul_rpow hDR.le (by linarith)]
      have v9:(H:E)/(H:E)^(4/3:E)=1/(H:E)^(1/3:E):=by
       rw [div_eq_mul_inv,one_div,← rpow_neg hHR.le,← rpow_neg hHR.le]
       conv_lhs=>arg 1;rw [← rpow_one (H:E)]
       rw [← rpa hHR];norm_num
      have u0:(D:E)^(4/3:E)/(D:E)^(5/3:E)=1/(D:E)^(1/3:E):=by
       rw [div_eq_mul_inv,one_div,← rpow_neg hDR.le,← rpow_neg hDR.le,← rpa hDR];norm_num
      calc
       A_max*(180000*(H:E)*(v:E)^(1/3:E)*A_max^(1/3:E)/(D:E)^(5/3:E))
         = 180000*(H:E)*(v:E)^(1/3:E)*(A_max*A_max^(1/3:E))/(D:E)^(5/3:E):=by ring
       _ = 180000*(v:E)^(1/3:E)*U^(4/3:E) * ((H:E)/(H:E)^(4/3:E))*((D:E)^(4/3:E)/(D:E)^(5/3:E)):=by rw [u1,w7];ring
       _ = 180000*(v:E)^(1/3:E)*U^(4/3:E) * (1/(H:E)^(1/3:E))*(1/(D:E)^(1/3:E)):=by rw [v9,u0]
       _ = _:=by ring
     _ <= 2*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)):=by
      have h18:180000*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)) = 180000*((v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E))):=by ring
      have h20:2*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)) = 200000*((v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E))):=by ring
      have:0<=(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)):=by positivity
      linarith
   linarith
  have v4:(S.card:E)<=2*((bigIdx.card:E)+(smallIdx.card:E)+1):=by
   have h1:t'<=bigIdx.card+smallIdx.card+1:=by omega
   have h2:S.card<=2*(bigIdx.card+smallIdx.card+1):=by
    have:=hS_le_2S';rw [q0] at this;omega
   exact_mod_cast h2
  have h2H:2*((H:E)/U)=2*(H:E)/U:=by ring
  have u9:2*(2000*(v:E)*U^4/(H:E)^4)=4000*(v:E)*U^4/(H:E)^4:=by ring
  have u8:2*(2*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E))) = 4*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)):=by ring
  linarith
lemma S5 (C δ:E) (hδ:0 < δ) :
  ∃ N₀:ℕ,1<=N₀/\∀ n:ℕ,N₀<=n->C<=(n:E)^δ:=by
 let M:E:=max C 1;have hM:1<=M:=lmr _ _;let N₀:ℕ:=⌈M^(1/δ)⌉₊+1;refine ⟨N₀,by omega,?_⟩;intro n hn
 have hnM:M^(1/δ)<=(n:E):=by
  have h1:M^(1/δ)<=(⌈M^(1/δ)⌉₊:E):=Nat.le_ceil _;have h2:(⌈M^(1/δ)⌉₊:E)<=(n:E):=by exact_mod_cast (show ⌈M^(1/δ)⌉₊<=n by omega)
  exact h1.trans h2
 have hrp:=rpl (by positivity) hnM hδ.le;rw [← rpm (by linarith),one_div_mul_cancel hδ.ne',rpow_one] at hrp;exact (lml C 1).trans hrp
lemma H3 (δ:E) (hδ:0 < δ) :
  ∃ N₀:ℕ,2<=N₀/\∀ n:ℕ,N₀<=n->((Nat.log 2 (2*n)+2:ℕ):E)<=(n:E)^δ:=by
 have q4:0 < δ/2*Real.log 2:=mul_pos (half_pos hδ) (Real.log_pos (by norm_num));obtain ⟨N1,_,hN1⟩:=S5 (2^(δ/2)/(δ/2*Real.log 2)+2) (δ/2) (half_pos hδ);refine ⟨max N1 2,lmr _ _,?_⟩;intro n hn
 have hn1:N1<=n:=ltr (lml _ _) hn;have q0:(0:E) < (n:E):=by exact_mod_cast (show 0 < n by omega)
 have h2k:(2:E)^(Nat.log 2 (2*n))<=2*(n:E):=by exact_mod_cast Nat.pow_log_le_self 2 (by omega:2*n≠0)
 have q1:(Nat.log 2 (2*n):E)*(δ/2*Real.log 2)<=(2*(n:E))^(δ/2):=by
  have h1:(Nat.log 2 (2*n):E)*(δ/2*Real.log 2) <= Real.exp ((Nat.log 2 (2*n):E)*(δ/2*Real.log 2)):=by linarith [Real.add_one_le_exp ((Nat.log 2 (2*n):E)*(δ/2*Real.log 2))]
  have h2:Real.exp ((Nat.log 2 (2*n):E)*(δ/2*Real.log 2)) = ((2:E)^(Nat.log 2 (2*n)))^(δ/2):=by rw [Real.rpow_def_of_pos (by positivity),log_pow];congr 1;ring
  have h3:((2:E)^(Nat.log 2 (2*n)))^(δ/2)<=(2*(n:E))^(δ/2) :=rpl (by positivity) h2k (half_pos hδ).le;exact h1.trans (h2 ▸ h3)
 have q6:(Nat.log 2 (2*n):E)<=(2^(δ/2)/(δ/2*Real.log 2))*(n:E)^(δ/2):=by
  rw [mul_rpow (by norm_num) q0.le] at q1;rw [div_mul_eq_mul_div,le_div_iff₀ q4];linarith
 have q2:(1:E)<=(n:E)^(δ/2) :=one_le_rpow (by exact_mod_cast (show 1<=n by omega)) (half_pos hδ).le;have q5:=hN1 n hn1;have q3:(n:E)^δ=(n:E)^(δ/2)*(n:E)^(δ/2):=by rw [← rpa q0];congr 1;ring
 push_cast
 calc
  (Nat.log 2 (2*n):E)+2
    <= (2^(δ/2)/(δ/2*Real.log 2))*(n:E)^(δ/2)+2*(n:E)^(δ/2):=by linarith
  _ = (2^(δ/2)/(δ/2*Real.log 2)+2)*(n:E)^(δ/2):=by ring
  _ <= (n:E)^(δ/2)*(n:E)^(δ/2) :=mlr q5 (rpow_nonneg q0.le _)
  _ = (n:E)^δ:=q3.symm
set_option maxHeartbeats 1600000 in
theorem H2 {ε:E} (hε:0 < ε) (hε_le:ε<=1/1000) :
  ∃ V₀:ℕ,1000<=V₀/\∀ v:ℕ,V₀<=v -> ∃ j∈Finset.Ioo 0 ⌈(v:E)^(1/5+ε)⌉₊,Squarefree (v+j):=by
 obtain ⟨N_log,_,hN_log⟩:=H3 (ε/10) (by linarith);obtain ⟨N_c1,_,hN_c1⟩:=S5 (10^8:E) (ε/10) (by linarith);obtain ⟨N_c2,_,hN_c2⟩:=S5 (10^8:E) (1/100:E) (by norm_num)
 let V₀:ℕ:=max 1000 (max N_log (max N_c1 N_c2));refine ⟨V₀,lml _ _,?_⟩;intro v hv;have u8:1000<=v:=ltr (lml _ _) hv;have w9:N_log<=v:=ltr (ltr (lml _ _) (lmr _ _)) hv
 have u2:N_c1<=v:=ltr (ltr (lml _ _) (ltr (lmr _ _) (lmr _ _))) hv;have u0:N_c2<=v:=ltr (ltr (lmr _ _) (ltr (lmr _ _) (lmr _ _))) hv
 have hvR:(0:E) < (v:E):=by exact_mod_cast (show 0 < v by omega)
 have q0:(1:E)<=(v:E):=by exact_mod_cast (show 1<=v by omega)
 have u1:(10^8:E)<=(v:E)^(ε/10):=hN_c1 v u2;have v9:(10^8:E)<=(v:E)^(1/100:E):=hN_c2 v u0;set H:ℕ:=⌈(v:E)^(1/5+ε)⌉₊;have w1:(v:E)^(1/5+ε)<=(H:E):=Nat.le_ceil _
 have q7:(10^8:E)<=(H:E):=by
  have h1:(v:E)^(1/100:E)<=(v:E)^(1/5+ε) :=rpe q0 (by linarith);linarith
 have z8:10^8<=H:=by exact_mod_cast q7
 have w2:(H:E)<=2*(v:E)^(1/5+ε):=by
  have h1:(H:E) < (v:E)^(1/5+ε)+1:=Nat.ceil_lt_add_one (by positivity);have h2:(1:E)<=(v:E)^(1/5+ε):=one_le_rpow q0 (by linarith);linarith
 let K:ℕ:=Nat.log 2 (2*v)+2;have w8:(K:E)<=(v:E)^(ε/10):=hN_log v w9;have q5:(0:E) < (K:E):=by exact_mod_cast (show 0 < K by dsimp [K];omega)
 let D_of:ℕ->ℕ:=fun t=>(H/4)*2^t
 have q3:∀ D:ℕ,H/4<=D->D^2 < 2*v -> ((T3 v H D).card:E)<=(H:E)/(8*(K:E)):=by
  intro D hD_lo hD_hi;have q2:1<=D:=by omega
  have hDR:(0:E) < (D:E):=by exact_mod_cast q2
  have o1:(H:E)/8<=(D:E):=by
   have:H<=4*D+3:=by omega
   have h1:(H:E)<=4*(D:E)+3:=by exact_mod_cast this
   linarith
  have o2:(D:E)<=2*(v:E)^(1/2:E):=by
   have h1:(D:E)^2<=4*(v:E):=by
    have:(D:E)^2 < 2*(v:E):=by exact_mod_cast hD_hi
    linarith
   have hrp:=rpl (sq_nonneg _) h1 (by norm_num:(0:E)<=1/2);rw [← rpn (D:E) 2,← rpm hDR.le,mul_rpow (by norm_num) hvR.le] at hrp;norm_num at hrp;exact hrp
  have q4:(v:E)^(1/5+9*ε/10)/8<=(H:E)/(8*(K:E)):=by
   have h1:(v:E)^(1/5+ε)/(v:E)^(ε/10)=(v:E)^(1/5+9*ε/10):=by rw [div_eq_mul_inv,← rpow_neg hvR.le,← rpa hvR];congr 1;ring
   rw [← h1];have h2:(v:E)^(1/5+ε)/(v:E)^(ε/10)<=(H:E)/(K:E) :=div_le_div₀ (by positivity) w1 q5 w8;have h3:(H:E)/(8*(K:E))=((H:E)/(K:E))/8:=by ring
   rw [h3];linarith
  have v6:(v:E)^(1/5+9*ε/10)/32<=(H:E)/(32*(K:E)):=by
   have:(H:E)/(32*(K:E))=((H:E)/(8*(K:E)))/4:=by ring
   linarith
  by_cases hA:(D:E)<=(v:E)^(1/4:E)
  ·
   have h4H:4*H<=D^2:=by
    have h1:(H/4)^2<=D^2:=Nat.pow_le_pow_left hD_lo 2;have h2:H<=4*(H/4)+3:=by omega
    have h3:4*H<=(H/4)^2:=by nlinarith
    omega
   have hHS:=S3 (show 1<=v by omega) q2 (show 1<=H by omega) h4H
   have ht1:(v:E)^(1/10:E)*(D:E)^(2/5:E)<=(v:E)^(1/5:E):=by
    have h1:(D:E)^(2/5:E)<=((v:E)^(1/4:E))^(2/5:E) :=rpl hDR.le hA (by norm_num);rw [← rpm hvR.le] at h1
    calc
     (v:E)^(1/10:E)*(D:E)^(2/5:E)
       <= (v:E)^(1/10:E)*(v:E)^((1/4:E)*(2/5:E)) :=
      mll h1 (by positivity)
     _ = (v:E)^(1/5:E):=by rw [← rpa hvR];congr 1;norm_num
   have ht2:(D:E)^(2/3:E)*(H:E)^(1/6:E)<=2*(v:E)^(1/5+ε/6):=by
    have h1:(D:E)^(2/3:E)<=(v:E)^(1/6:E):=by
     have h:=rpl hDR.le hA (by norm_num:(0:E)<=2/3);rw [← rpm hvR.le] at h;norm_num at h;exact h
    have h2:(H:E)^(1/6:E)<=2*(v:E)^((1/5+ε)/6):=by
     have h:=rpl (ncn H) w2 (by norm_num:(0:E)<=1/6);rw [mul_rpow (by norm_num) (by positivity),← rpm hvR.le] at h
     have o5:(2:E)^(1/6:E)<=2:=by
      calc
       (2:E)^(1/6:E)<=(2:E)^(1:E):=rpe (by norm_num) (by norm_num)
       _ = 2:=rpow_one 2
     calc
      (H:E)^(1/6:E)<=(2:E)^(1/6:E)*(v:E)^((1/5+ε)*(1/6:E)):=h
      _ <= 2*(v:E)^((1/5+ε)/6):=by
       rw [show (1/5+ε)*(1/6:E)=(1/5+ε)/6 by ring];exact mlr o5 (by positivity)
    calc
     (D:E)^(2/3:E)*(H:E)^(1/6:E)
       <= (v:E)^(1/6:E)*(2*(v:E)^((1/5+ε)/6)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
     _ = 2*((v:E)^(1/6:E)*(v:E)^((1/5+ε)/6)):=by ring
     _ = 2*(v:E)^(1/5+ε/6):=by rw [← rpa hvR];congr 1;ring
   have ht3:(H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E)<=2*(v:E)^(1/5+ε/6):=by
    have h1:(D:E)/(v:E)^(1/4:E)<=1:=(div_le_one (by positivity)).mpr hA
    have h2:(H:E)^(1/4:E)<=2*(v:E)^((1/5+ε)/4):=by
     have h:=rpl (ncn H) w2 (by norm_num:(0:E)<=1/4);rw [mul_rpow (by norm_num) (by positivity),← rpm hvR.le] at h
     have o6:(2:E)^(1/4:E)<=2:=by
      calc
       (2:E)^(1/4:E)<=(2:E)^(1:E):=rpe (by norm_num) (by norm_num)
       _ = 2:=rpow_one 2
     calc
      (H:E)^(1/4:E)<=(2:E)^(1/4:E)*(v:E)^((1/5+ε)*(1/4:E)):=h
      _ <= 2*(v:E)^((1/5+ε)/4):=by
       rw [show (1/5+ε)*(1/4:E)=(1/5+ε)/4 by ring];exact mlr o6 (by positivity)
    have h3:(v:E)^((1/5+ε)/4)<=(v:E)^(1/5+ε/6) :=rpe q0 (by linarith)
    calc
     (H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E)
       = (H:E)^(1/4:E)*((D:E)/(v:E)^(1/4:E)):=by ring
     _ <= (H:E)^(1/4:E)*1:=mll h1 (by positivity)
     _ = (H:E)^(1/4:E):=mul_one _
     _ <= 2*(v:E)^(1/5+ε/6):=by linarith
   have ht4:(1:E)<=(v:E)^(1/5+ε/6):=one_le_rpow q0 (by linarith);have ht1':(v:E)^(1/5:E)<=(v:E)^(1/5+ε/6) :=rpe q0 (by linarith);have z0:((T3 v H D).card:E)<=18*10^5*(v:E)^(1/5+ε/6):=by linarith
   have w0:8*(18*10^5:E)<=(v:E)^(9*ε/10-ε/6):=by
    have h1:(v:E)^(ε/10)<=(v:E)^(9*ε/10-ε/6) :=rpe q0 (by linarith);linarith
   have v2:18*10^5*(v:E)^(1/5+ε/6)<=(v:E)^(1/5+9*ε/10)/8:=by
    rw [le_div_iff₀ (by norm_num)]
    calc
     18*10^5*(v:E)^(1/5+ε/6)*8
       = (8*(18*10^5:E))*(v:E)^(1/5+ε/6):=by ring
     _ <= (v:E)^(9*ε/10-ε/6)*(v:E)^(1/5+ε/6) :=mlr w0 (by positivity)
     _ = (v:E)^(1/5+9*ε/10):=by rw [← rpa hvR];congr 1;ring
   exact z0.trans (v2.trans q4)
  ·
   push Not at hA
   by_cases hB:(D:E)<=(v:E)^(2/5-ε)
   ·
    have hHD:704*H < D:=by
     have h1:(704:E)*(H:E)<=1408*(v:E)^(1/5+ε):=by linarith
     have h2:(1408:E)<=(v:E)^(1/100:E):=by linarith
     have h3:(v:E)^(1/100:E)<=(v:E)^(1/20-ε) :=rpe q0 (by linarith)
     have h4:1408*(v:E)^(1/5+ε) < (v:E)^(1/4:E):=by
      have o8:(1408:E)*(v:E)^(1/5+ε)<=(v:E)^(1/20-ε)*(v:E)^(1/5+ε) :=mlr (h2.trans h3) (by positivity);have heq:(v:E)^(1/20-ε)*(v:E)^(1/5+ε)=(v:E)^(1/4:E):=by rw [← rpa hvR];congr 1;ring
      have w5:(1408:E) < (v:E)^(1/20-ε):=by linarith
      calc
       1408*(v:E)^(1/5+ε) < (v:E)^(1/20-ε)*(v:E)^(1/5+ε) :=mul_lt_mul_of_pos_right w5 (by positivity)
       _ = (v:E)^(1/4:E):=heq
     have:(704*(H:E)) < (D:E):=by linarith
     exact_mod_cast this
    have z9:256*H*D^2 < 3*v:=by
     have h1:256*(H:E)*(D:E)^2<=512*(v:E)^(1-ε):=by
      have hD2:(D:E)^2<=(v:E)^(4/5-2*ε):=by
       have h:=pow_le_pow_left₀ hDR.le hB 2;rw [← rpn ((v:E)^(2/5-ε)) 2,← rpm hvR.le] at h;exact h.trans_eq (by congr 1;push_cast;ring)
      calc
       256*(H:E)*(D:E)^2<=256*(2*(v:E)^(1/5+ε))*(v:E)^(4/5-2*ε):=by
        have:=mul_le_mul w2 hD2 (sq_nonneg _) (by positivity)
        linarith
       _ = 512*((v:E)^(1/5+ε)*(v:E)^(4/5-2*ε)):=by ring
       _ = 512*(v:E)^(1-ε):=by rw [← rpa hvR];congr 1;ring
     have o4:(512:E) < 3*(v:E)^ε:=by
      have:(v:E)^(ε/10)<=(v:E)^ε:=rpe q0 (by linarith)
      linarith
     have h2:512*(v:E)^(1-ε) < 3*(v:E):=by
      calc
       512*(v:E)^(1-ε) < (3*(v:E)^ε)*(v:E)^(1-ε) :=mul_lt_mul_of_pos_right o4 (by positivity)
       _ = 3*((v:E)^ε*(v:E)^(1-ε)):=by ring
       _ = 3*(v:E):=by rw [← rpa hvR];simp
     have:(256*(H:E)*(D:E)^2) < 3*(v:E):=lt_of_le_of_lt h1 h2
     exact_mod_cast this
    let U:E:=(v:E)^(ε/2);have v5:1<=U:=one_le_rpow q0 (by linarith);have hRB:=M6 (show 1<=v by omega) q2 (show 1<=H by omega) v5 hHD z9
    have z4:2*(H:E)/U<=(H:E)/(32*(K:E)):=by
     have e0:64*(K:E)<=U:=by
      have h1:(v:E)^(ε/10)*(v:E)^(ε/10)<=(v:E)^(ε/2):=by
       rw [← rpa hvR];exact rpe q0 (by linarith)
      have h2:64*(K:E)<=(v:E)^(ε/10)*(v:E)^(ε/10) :=mul_le_mul (by linarith) w8 q5.le (by positivity);exact h2.trans h1
     have v4:0 < U:=by positivity
     rw [div_le_div_iff₀ v4 (by positivity)];nlinarith [mul_nonneg (ncn H) (by linarith:(0:E)<=U-64*(K:E))]
    have z3:4000*(v:E)*U^4/(H:E)^4<=(H:E)/(32*(K:E)):=by
     have hU4:U^4=(v:E)^(2*ε):=by dsimp [U];rw [← rpn _ 4,← rpm hvR.le];congr 1;ring
     have hH4:(v:E)^(4/5+4*ε)<=(H:E)^4:=by
      have h:=pow_le_pow_left₀ (by positivity) w1 4;rw [← rpn ((v:E)^(1/5+ε)) 4,← rpm hvR.le] at h;exact (by congr 1;push_cast;ring:(v:E)^(4/5+4*ε)=_).trans_le h
     have u7:4000*(v:E)*U^4/(H:E)^4<=4000*(v:E)^(1/5-2*ε):=by
      rw [hU4]
      calc
       4000*(v:E)*(v:E)^(2*ε)/(H:E)^4
         <= 4000*(v:E)*(v:E)^(2*ε)/(v:E)^(4/5+4*ε) :=
        dll (by positivity) (by positivity) hH4
       _ = 4000*((v:E)^(1:E)*(v:E)^(2*ε)*((v:E)^(4/5+4*ε))⁻¹):=by rw [rpow_one];ring
       _ = 4000*(v:E)^(1/5-2*ε):=by rw [← rpow_neg hvR.le,← rpa hvR,← rpa hvR];congr 2;ring
     have u6:4000*(v:E)^(1/5-2*ε)<=(v:E)^(1/5+9*ε/10)/32:=by
      rw [le_div_iff₀ (by norm_num)]
      have h1:(32*4000:E)<=(v:E)^(29*ε/10):=by
       have:(v:E)^(ε/10)<=(v:E)^(29*ε/10) :=rpe q0 (by linarith)
       linarith
      calc
       4000*(v:E)^(1/5-2*ε)*32=(32*4000:E)*(v:E)^(1/5-2*ε):=by ring
       _ <= (v:E)^(29*ε/10)*(v:E)^(1/5-2*ε) :=mlr h1 (by positivity)
       _ = (v:E)^(1/5+9*ε/10):=by rw [← rpa hvR];congr 1;ring
     linarith
    have z2:4*10^5*(v:E)^(1/3:E)*U^(4/3:E) / ((H:E)^(1/3:E)*(D:E)^(1/3:E))<=(H:E)/(32*(K:E)):=by
     have z7:U^(4/3:E)=(v:E)^(2*ε/3):=by dsimp [U];rw [← rpm hvR.le];congr 1;ring
     have o0:(v:E)^((1/5+ε)/3)<=(H:E)^(1/3:E):=by
      have h:=rpl (by positivity) w1 (by norm_num:(0:E)<=1/3);rw [← rpm hvR.le] at h;convert h using 2;ring
     have o3:(v:E)^(1/12:E)<=(D:E)^(1/3:E):=by
      have h:=rpl (by positivity) hA.le (by norm_num:(0:E)<=1/3);rw [← rpm hvR.le] at h;norm_num at h;exact h
     have u7:4*10^5*(v:E)^(1/3:E)*U^(4/3:E) / ((H:E)^(1/3:E)*(D:E)^(1/3:E)) <= 4*10^5*(v:E)^(11/60+ε/3):=by
      rw [z7]
      calc
       _ <= 4*10^5*(v:E)^(1/3:E)*(v:E)^(2*ε/3) / ((v:E)^((1/5+ε)/3)*(v:E)^(1/12:E)) := dll (by positivity) (by positivity)
         (mul_le_mul o0 o3 (by positivity) (by positivity))
       _ = 4*10^5*((v:E)^(1/3:E)*(v:E)^(2*ε/3) * (((v:E)^((1/5+ε)/3))⁻¹*((v:E)^(1/12:E))⁻¹)):=by rw [div_eq_mul_inv,mul_inv];ring
       _ = 4*10^5*(v:E)^(11/60+ε/3):=by
        rw [← rpow_neg hvR.le,← rpow_neg hvR.le,← rpa hvR,← rpa hvR,← rpa hvR];congr 2;ring
     have u6:4*10^5*(v:E)^(11/60+ε/3)<=(v:E)^(1/5+9*ε/10)/32:=by
      rw [le_div_iff₀ (by norm_num)]
      have h1:(32*(4*10^5):E)<=(v:E)^(1/60+17*ε/30):=by
       have:(v:E)^(1/100:E)<=(v:E)^(1/60+17*ε/30) :=rpe q0 (by linarith)
       linarith
      calc
       4*10^5*(v:E)^(11/60+ε/3)*32
         = (32*(4*10^5):E)*(v:E)^(11/60+ε/3):=by ring
       _ <= (v:E)^(1/60+17*ε/30)*(v:E)^(11/60+ε/3) :=mlr h1 (by positivity)
       _ = (v:E)^(1/5+9*ε/10):=by rw [← rpa hvR];congr 1;ring
     linarith
    have z1:(4:E)<=(H:E)/(32*(K:E)):=by
     have:(v:E)^(1/100:E)<=(v:E)^(1/5+9*ε/10) :=rpe q0 (by linarith)
     linarith
    have h4x:4*((H:E)/(32*(K:E)))=(H:E)/(8*(K:E)):=by ring
    linarith
   ·
    push Not at hB
    have hHD:14*H < D:=by
     have h1:14*(H:E)<=28*(v:E)^(1/5+ε):=by linarith
     have h2:(28:E) < (v:E)^(1/5-2*ε):=by
      have:(v:E)^(1/100:E)<=(v:E)^(1/5-2*ε) :=rpe q0 (by linarith)
      linarith
     have h3:28*(v:E)^(1/5+ε) < (v:E)^(2/5-ε):=by
      calc
       28*(v:E)^(1/5+ε) < (v:E)^(1/5-2*ε)*(v:E)^(1/5+ε) :=mul_lt_mul_of_pos_right h2 (by positivity)
       _ = (v:E)^(2/5-ε):=by rw [← rpa hvR];congr 1;ring
     have:14*(H:E) < (D:E):=by linarith
     exact_mod_cast this
    have hvD:8*(v+H) < D^3:=by
     have w6:(H:E)<=(v:E):=by
      have:(v:E)^(1/5+ε)<=(v:E)^(1/2:E) :=rpe q0 (by linarith)
      have:(2:E)<=(v:E)^(1/2:E):=by
       have h:=rpe q0 (show (1/100:E)<=1/2 by norm_num);linarith
      have hv2:(v:E)^(1/2:E)*(v:E)^(1/2:E)=(v:E):=by rw [← rpa hvR];norm_num
      nlinarith
     have h1:8*((v:E)+(H:E))<=16*(v:E):=by linarith
     have h2:(16:E) < (v:E)^(1/5-3*ε):=by
      have:(v:E)^(1/100:E)<=(v:E)^(1/5-3*ε) :=rpe q0 (by linarith)
      linarith
     have h3:16*(v:E) < (v:E)^(6/5-3*ε):=by
      calc
       16*(v:E) < (v:E)^(1/5-3*ε)*(v:E):=mul_lt_mul_of_pos_right h2 hvR
       _ = (v:E)^(6/5-3*ε):=by
        conv_lhs=>arg 2;rw [← rpow_one (v:E)]
        rw [← rpa hvR];congr 1;ring
     have h4:(v:E)^(6/5-3*ε) < (D:E)^3:=by
      have h:=pow_lt_pow_left₀ hB (by positivity) (by norm_num:3≠0);rw [← rpn _ 3,← rpm hvR.le] at h;exact (by congr 1;push_cast;ring:(v:E)^(6/5-3*ε)=_).trans_lt h
     have:8*((v:E)+(H:E)) < (D:E)^3:=by linarith
     exact_mod_cast this
    have hRC:=M5 (show 1<=v by omega) q2 (show 1<=H by omega) hHD hvD
    have u7:(2*(v:E)/(D:E))^(1/3:E)<=2*(v:E)^(1/5+ε/3):=by
     have h1:2*(v:E)/(D:E)<=2*(v:E)^(3/5+ε):=by
      calc
       2*(v:E)/(D:E)<=2*(v:E)/(v:E)^(2/5-ε) :=dll (by positivity) (by positivity) hB.le
       _ = 2*((v:E)^(1:E)*((v:E)^(2/5-ε))⁻¹):=by rw [rpow_one];ring
       _ = 2*(v:E)^(3/5+ε):=by rw [← rpow_neg hvR.le,← rpa hvR];congr 2;ring
     have hrp:=rpl (by positivity) h1 (by norm_num:(0:E)<=1/3);rw [mul_rpow (by norm_num) (by positivity),← rpm hvR.le] at hrp
     have o7:(2:E)^(1/3:E)<=2:=by
      calc
       (2:E)^(1/3:E)<=(2:E)^(1:E):=rpe (by norm_num) (by norm_num)
       _ = 2:=rpow_one 2
     calc
      (2*(v:E)/(D:E))^(1/3:E)<=(2:E)^(1/3:E)*(v:E)^((3/5+ε)*(1/3:E)):=hrp
      _ <= 2*(v:E)^(1/5+ε/3):=by
       rw [show (3/5+ε)*(1/3:E)=1/5+ε/3 by ring];exact mlr o7 (by positivity)
    have u6:2*(v:E)^(1/5+ε/3)+1<=(v:E)^(1/5+9*ε/10)/8:=by
     have h1:(1:E)<=(v:E)^(1/5+ε/3):=one_le_rpow q0 (by linarith)
     have h2:(24:E)<=(v:E)^(17*ε/30):=by
      have:(v:E)^(ε/10)<=(v:E)^(17*ε/30) :=rpe q0 (by linarith)
      linarith
     rw [le_div_iff₀ (by norm_num)]
     calc
      (2*(v:E)^(1/5+ε/3)+1)*8<=24*(v:E)^(1/5+ε/3):=by linarith
      _ <= (v:E)^(17*ε/30)*(v:E)^(1/5+ε/3) :=mlr h2 (by positivity)
      _ = (v:E)^(1/5+9*ε/10):=by rw [← rpa hvR];congr 1;ring
    linarith
 by_contra hnone
 push Not at hnone
 have w6:H<=v:=by
  have h1:(v:E)^(1/5+ε)<=(v:E)^(1/2:E) :=rpe q0 (by linarith)
  have h2:(2:E)<=(v:E)^(1/2:E):=by
   have:=rpe q0 (show (1/100:E)<=1/2 by norm_num)
   linarith
  have h3:(v:E)^(1/2:E)*(v:E)^(1/2:E)=(v:E):=by rw [← rpa hvR];norm_num
  have:(H:E)<=(v:E):=by nlinarith
  exact_mod_cast this
 let Jsmall:=(Finset.Ioo 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j)
 let Jdyad:ℕ->Finset ℕ:=fun t =>
  (Finset.Ioo 0 H).filter (fun j=>∃ p∈Finset.Ico (D_of t) (2*D_of t),Nat.Prime p/\p^2∣v+j)
 let Tgood:=(rg K).filter (fun t=>(D_of t)^2 < 2*v)
 have v3:Finset.Ioo 0 H⊆Jsmall∪Tgood.biUnion Jdyad:=by
  intro j hj;have z6:=mfi.mp hj;have v0:=hnone j hj;rw [Nat.squarefree_iff_prime_squarefree] at v0
  push Not at v0
  obtain ⟨p,hp_pr,hp_dvd⟩:=v0;have q1:p^2∣v+j:=by simpa [sq] using hp_dvd
  have q8:p^2 < 2*v:=by
   have h1:p^2<=v+j:=Nat.le_of_dvd (by omega) q1;omega
  by_cases hp_sm:p < H/4
  · exact Finset.mem_union_left _ (mf.mpr ⟨hj,p,hp_sm,hp_pr,q1⟩)
  ·
   apply Finset.mem_union_right;have z5:1<=p/(H/4):=Nat.div_pos (by omega) (by omega);let t:=Nat.log 2 (p/(H/4));have u3:2^t<=p/(H/4):=Nat.pow_log_le_self 2 (by omega);have u4:p/(H/4) < 2^(t+1):=Nat.lt_pow_succ_log_self (by norm_num) _
   have q6:D_of t<=p:=by
    dsimp [D_of]
    calc
     (H/4)*2^t<=(H/4)*(p/(H/4)):=Nat.mul_le_mul_left _ u3
     _ <= p:=Nat.mul_div_le p (H/4)
   have q9:p < 2*D_of t:=by
    dsimp [D_of]
    have h1:p < (H/4)*(p/(H/4)+1):=by
     have:=Nat.div_add_mod p (H/4)
     have:=Nat.mod_lt p (show 0 < H/4 by omega)
     nlinarith
    have h2:p/(H/4)+1<=2^(t+1):=u4;have h3:(H/4)*2^(t+1)=2*((H/4)*2^t):=by rw [pow_succ];ring
    calc
     p < (H/4)*(p/(H/4)+1):=h1
     _ <= (H/4)*2^(t+1):=Nat.mul_le_mul_left _ h2
     _ = 2*((H/4)*2^t):=h3
   have w4:t < K:=by
    have v1:p/(H/4)<=2*v:=by
     have u5:p<=2*v:=by nlinarith
     exact ltr (Nat.div_le_self p (H/4)) u5
    have u9:t<=Nat.log 2 (2*v):=Nat.log_mono_right v1;dsimp [K];omega
   have w3:(D_of t)^2 < 2*v:=lt_of_le_of_lt (Nat.pow_le_pow_left q6 2) q8;exact mbu.mpr ⟨t,mf.mpr ⟨mrg.mpr w4,w3⟩,mf.mpr ⟨hj,p,mfo.mpr ⟨q6,q9⟩,hp_pr,q1⟩⟩
 have w7:((Finset.Ioo 0 H).card:E) <= (Jsmall.card:E)+∑ t∈Tgood,((Jdyad t).card:E):=by
  have h1:(Finset.Ioo 0 H).card<=Jsmall.card+(Tgood.biUnion Jdyad).card :=(clc v3).trans (Finset.card_union_le _ _);have h2:(Tgood.biUnion Jdyad).card<=∑ t∈Tgood,(Jdyad t).card:=card_biUnion_le
  exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
 have v7:(Jsmall.card:E) < (3/4:E)*(H:E):=Q5 v H (by omega)
 have v8:∑ t∈Tgood,((Jdyad t).card:E)<=(H:E)/8:=by
  calc
   ∑ t∈Tgood,((Jdyad t).card:E)<=∑ t∈Tgood,((T3 v H (D_of t)).card:E):=by
    apply sls;intro t _
    have hDH:H<=(D_of t)^2:=by
     have h1:H/4<=D_of t:=by dsimp [D_of];exact Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) t)
     have h2:H<=4*(H/4)+3:=by omega
     have h3:(H/4)^2<=(D_of t)^2:=Nat.pow_le_pow_left h1 2;nlinarith
    exact_mod_cast G3 v H (D_of t) hDH
   _ <= ∑ _t∈Tgood,((H:E)/(8*(K:E))):=by
    apply sls;intro t ht;have hD_lo:H/4<=D_of t:=by dsimp [D_of];exact Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) t)
    exact q3 (D_of t) hD_lo (mf.mp ht).2
   _ = (Tgood.card:E)*((H:E)/(8*(K:E))):=by simp
   _ <= (K:E)*((H:E)/(8*(K:E))):=by
    have hle:Tgood.card<=K:=(card_filter_le _ _).trans (card_range K).le;exact mlr (by exact_mod_cast hle) (by positivity)
   _ = (H:E)/8:=by field_simp [q5.ne']
 have o9:((Finset.Ioo 0 H).card:E)=(H:E)-1:=by rw [Nat.card_Ioo,Nat.sub_zero,Nat.cast_sub (by omega:1<=H),Nat.cast_one]
 linarith
theorem R5 {ε:E} (hε:0 < ε) (hε_le:ε<=1/1000) :
  ∃ N₀:ℕ,1000<=N₀/\∀ N:ℕ,N₀<=N->∀ v H:ℕ,v < N -> (N:E)^(1/5+ε)<=(H:E) -> ∃ j∈Finset.Ioo 0 H,Squarefree (v+j):=by
 obtain ⟨V₀,hV₀_ge,hnear⟩:=H2 hε hε_le;let N₀:ℕ:=(16*V₀)^5
 refine ⟨N₀,by
  dsimp [N₀]
  exact ltr hV₀_ge (ltr (by omega:V₀<=16*V₀) (Nat.le_self_pow (by norm_num) _)),?_⟩
 intro N hN v H hvN hH_ge;have q3:(0:E) < (N:E):=by exact_mod_cast (show 0 < N by dsimp [N₀] at hN;nlinarith)
 by_cases hv:V₀<=v
 ·
  obtain ⟨j,hj,hsq⟩:=hnear v hv
  have q0:⌈(v:E)^(1/5+ε)⌉₊<=H:=by
   apply Nat.ceil_le.mpr;have h1:(v:E)^(1/5+ε)<=(N:E)^(1/5+ε) :=rpl (ncn v) (by exact_mod_cast hvN.le) (by linarith);exact h1.trans hH_ge
  have q2:j∈Finset.Ioo 0 H:=by
   rcases mfi.mp hj with ⟨h1,h2⟩;exact mfi.mpr ⟨h1,ltl h2 q0⟩
  exact ⟨j,q2,hsq⟩
 ·
  let M:ℕ:=16*V₀
  have q1:M<=H:=by
   have h1:(M:E)^5<=(N:E):=by exact_mod_cast hN
   have hrp:=rpl (by positivity) h1 (by norm_num:(0:E)<=1/5);rw [← rpn (M:E) 5,← rpm (ncn M)] at hrp;norm_num at hrp
   have h2:(N:E)^(1/5:E)<=(N:E)^(1/5+ε) := rpe (by exact_mod_cast (show 1<=N by dsimp [N₀] at hN;nlinarith))
     (by linarith)
   have:(M:E)<=(H:E):=hrp.trans (h2.trans hH_ge)
   exact_mod_cast this
  have hvM:v+M<=(M/4)^2:=by
   have hM4:M/4=4*V₀:=by dsimp [M];omega
   rw [hM4];dsimp [M];nlinarith
  obtain ⟨j,hj,hsq⟩:=K2 v M (by dsimp [M];omega) hvM
  have q2:j∈Finset.Ioo 0 H:=by
   rcases mfi.mp hj with ⟨h1,h2⟩;exact mfi.mpr ⟨h1,ltl h2 q1⟩
  exact ⟨j,q2,hsq⟩
lemma P8 (a b:ℤ) (hb:0 < b) :
  ∃ q:ℤ,|(q:E)*(b:E)-(a:E)| <= (b:E)/2:=by
 let r:ℤ:=a % b;let d:ℤ:=a/b;have q0:b*d+r=a:=Int.mul_ediv_add_emod a b;have hr0:0<=r:=Int.emod_nonneg a (ne_of_gt hb);have hrb:r < b:=Int.emod_lt_of_pos a hb
 by_cases hhalf:2*r<=b
 ·
  refine ⟨d,?_⟩
  have heq:(d:E)*(b:E)-(a:E)=-(r:E):=by
   have:(b:E)*(d:E)+(r:E)=(a:E):=by exact_mod_cast q0
   linarith
  rw [heq,abs_neg,aon (by exact_mod_cast hr0)];have h2:2*(r:E)<=(b:E):=by exact_mod_cast hhalf
  linarith
 ·
  refine ⟨d+1,?_⟩
  have heq:((d+1:ℤ):E)*(b:E)-(a:E)=(b:E)-(r:E):=by
   have:(b:E)*(d:E)+(r:E)=(a:E):=by exact_mod_cast q0
   push_cast;linarith
  have q1:(r:E) < (b:E):=by exact_mod_cast hrb
  rw [heq,aon (by linarith)];have h2:(b:E) < 2*(r:E):=by exact_mod_cast (lt_of_not_ge hhalf)
  linarith
lemma D2 {M i i':ℕ} (hi:i < M) (hi':i' < M)
  (hdvd:(M:ℤ)∣((i:ℤ)-(i':ℤ))):i=i':=by
 obtain ⟨k,hk⟩:=hdvd
 have hk0:k=0:=by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
   have:k<=-1:=by omega
   have:(M:ℤ)*k<=-(M:ℤ):=by nlinarith
   omega
  ·
   have:1<=k:=by omega
   have:(M:ℤ)<=(M:ℤ)*k:=by nlinarith
   omega
 rw [hk0,mul_zero] at hk;omega
lemma Q3 (c r m:ℤ) (hm:0 < m) (hcop:IsCoprime c m)
  (lo hi:E) (hlo:lo<=hi) :
  (((Finset.Icc ⌊lo⌋ ⌈hi⌉).filter (fun z:ℤ=>m∣c*z-r)).card:E) <= (hi-lo)/(m:E)+3:=by
 let S:=(Finset.Icc ⌊lo⌋ ⌈hi⌉).filter (fun z:ℤ=>m∣c*z-r);change (S.card:E)<=(hi-lo)/(m:E)+3
 by_cases hne:S.Nonempty
 ·
  obtain ⟨z0,hz0⟩:=hne;have q2:m∣c*z0-r:=(mf.mp hz0).2
  have q1:∀ z∈S,m∣z-z0:=by
   intro z hz;have hzd:m∣c*z-r:=(mf.mp hz).2
   have q7:m∣c*(z-z0):=by
    have:c*(z-z0)=(c*z-r)-(c*z0-r):=by ring
    rw [this];exact dvd_sub hzd q2
   exact hcop.symm.dvd_of_dvd_mul_left q7
  let zmin:=S.min' ⟨z0,hz0⟩;have q0:zmin∈S:=Finset.min'_mem S _;have q3:⌊lo⌋<=zmin:=(mfc.mp (mf.mp q0).1).1;let g:ℤ->ℕ:=fun z=>((z-zmin)/m).toNat
  have q5:Set.InjOn g (S:Set ℤ):=by
   intro x hx y hy hxy;have w4:zmin<=x:=min'_le S x hx;have w3:zmin<=y:=min'_le S y hy
   have hdx:m∣x-zmin:=by
    have:x-zmin=(x-z0)-(zmin-z0):=by ring
    rw [this];exact dvd_sub (q1 x hx) (q1 zmin q0)
   have hdy:m∣y-zmin:=by
    have:y-zmin=(y-z0)-(zmin-z0):=by ring
    rw [this];exact dvd_sub (q1 y hy) (q1 zmin q0)
   obtain ⟨kx,hkx⟩:=hdx;obtain ⟨ky,hky⟩:=hdy;have w6:0<=kx:=by nlinarith
   have w5:0<=ky:=by nlinarith
   have hgx:g x=kx.toNat:=by dsimp [g];rw [hkx,Int.mul_ediv_cancel_left _ (ne_of_gt hm)]
   have hgy:g y=ky.toNat:=by dsimp [g];rw [hky,Int.mul_ediv_cancel_left _ (ne_of_gt hm)]
   rw [hgx,hgy] at hxy;have w0:kx=ky:=by omega
   rw [w0] at hkx;omega
  have q4:∀ z∈S,(g z:E)<=(hi-lo)/(m:E)+2:=by
   intro z hz;have w2:zmin<=z:=min'_le S z hz;have q9:z<=⌈hi⌉:=(mfc.mp (mf.mp hz).1).2
   have hdx:m∣z-zmin:=by
    have:z-zmin=(z-z0)-(zmin-z0):=by ring
    rw [this];exact dvd_sub (q1 z hz) (q1 zmin q0)
   obtain ⟨k,hk⟩:=hdx;have hk0:0<=k:=by nlinarith
   have hgz:g z=k.toNat:=by dsimp [g];rw [hk,Int.mul_ediv_cancel_left _ (ne_of_gt hm)]
   rw [hgz];have hkR:((k.toNat:ℕ):E)=(k:E):=by exact_mod_cast Int.toNat_of_nonneg hk0
   rw [hkR];have hmR:(0:E) < (m:E):=by exact_mod_cast hm
   have h1:(z:E)<=hi+1:=by
    have:(z:E)<=(⌈hi⌉:E):=by exact_mod_cast q9
    linarith [Int.ceil_lt_add_one hi]
   have h2:lo-1 < (zmin:E):=by
    have:(⌊lo⌋:E)<=(zmin:E):=by exact_mod_cast q3
    linarith [Int.sub_one_lt_floor lo]
   have hmk:(m:E)*(k:E)=(z:E)-(zmin:E):=by exact_mod_cast hk.symm
   have hm1:(1:E)<=(m:E):=by exact_mod_cast hm
   have q6:(k:E)*(m:E)<=(hi-lo)+2*(m:E):=by nlinarith
   have q8:(k:E)<=((hi-lo)+2*(m:E))/(m:E):=(le_div_iff₀ hmR).mpr q6;have w1:((hi-lo)+2*(m:E))/(m:E)=(hi-lo)/(m:E)+2:=by field_simp [hmR.ne']
   linarith
  let N:ℕ:=⌊(hi-lo)/(m:E)+2⌋₊+1
  have hsub:S.image g⊆rg N:=by
   intro t ht;rcases mim.mp ht with ⟨z,hz,rfl⟩;rw [mrg];have hle:=q4 z hz
   have hlt:(g z:E) < (N:E):=by
    dsimp [N];push_cast;linarith [Nat.lt_floor_add_one ((hi-lo)/(m:E)+2)]
   exact_mod_cast hlt
  have hcard:S.card<=N:=by
   calc
    S.card=(S.image g).card:=(Finset.card_image_iff.mpr q5).symm
    _ <= (rg N).card:=clc hsub
    _ = N:=card_range N
  have hN:(N:E)<=(hi-lo)/(m:E)+3:=by
   dsimp [N];push_cast
   have hnn:0<=(hi-lo)/(m:E)+2:=by
    have hmR:(0:E) < (m:E):=by exact_mod_cast hm
    have:0<=(hi-lo)/(m:E):=div_nonneg (sub_nonneg.mpr hlo) hmR.le
    linarith
   linarith [Nat.floor_le hnn]
  exact (by exact_mod_cast hcard:(S.card:E)<=(N:E)).trans hN
 ·
  rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty,Nat.cast_zero];have hmR:(0:E) < (m:E):=by exact_mod_cast hm
  have:0<=(hi-lo)/(m:E):=div_nonneg (sub_nonneg.mpr hlo) hmR.le
  linarith
lemma P9 (lo hi:E) (hlo:lo<=hi) :
  ((Finset.Icc ⌊lo⌋ ⌈hi⌉).card:E)<=(hi-lo)+3:=by
 have h:=Q3 1 0 1 (by decide) isCoprime_one_right lo hi hlo;simp only [one_mul,sub_zero,one_dvd,Finset.filter_true,Int.cast_one,div_one] at h;exact h
lemma K8 (N:E × E->E)
  (hadd:∀ u v,N (u.1+v.1,u.2+v.2)<=N u+N v)
  (hsmul:∀ (t:E) (u:E × E),N (t*u.1,t*u.2) = |t| * N u)
  (w1 w2:ℤ × ℤ) (hdet:w1.1*w2.2-w1.2*w2.1≠0)
  (hw1:N (w1.1,w1.2)<=1) (hw2:N (w2.1,w2.2)<=1) :
  ∃ e1 e2:ℤ × ℤ,(e1.1*e2.2-e1.2*e2.1=1\/e1.1*e2.2-e1.2*e2.1=-1) /\ N (e1.1,e1.2)<=1/\N (e2.1,e2.2)<=3/2:=by
 have q8:w1.1≠0\/w1.2≠0:=by
  by_contra h;push Not at h;rw [h.1,h.2] at hdet;simp at hdet
 let g:ℤ:=(Int.gcd w1.1 w1.2:ℤ)
 have q4:0 < g:=by
  have w6:0 < Int.gcd w1.1 w1.2:=by
   rcases q8 with h1 | h2
   · exact Int.gcd_pos_of_ne_zero_left w1.2 h1
   · exact Int.gcd_pos_of_ne_zero_right w1.1 h2
  dsimp [g];exact_mod_cast w6
 have w9:g∣w1.1:=Int.gcd_dvd_left w1.1 w1.2;have w8:g∣w1.2:=Int.gcd_dvd_right w1.1 w1.2;let e1:ℤ × ℤ:=(w1.1/g,w1.2/g);have q1:g*e1.1=w1.1:=Int.mul_ediv_cancel' w9;have q0:g*e1.2=w1.2:=Int.mul_ediv_cancel' w8
 have v0:IsCoprime e1.1 e1.2:=by
  have v1:=Int.gcd_eq_gcd_ab w1.1 w1.2;refine ⟨Int.gcdA w1.1 w1.2,Int.gcdB w1.1 w1.2,?_⟩
  have w7:g*(Int.gcdA w1.1 w1.2*e1.1+Int.gcdB w1.1 w1.2*e1.2)=g*1:=by
   calc
    g*(Int.gcdA w1.1 w1.2*e1.1+Int.gcdB w1.1 w1.2*e1.2)
     = (g*e1.1)*Int.gcdA w1.1 w1.2+(g*e1.2)*Int.gcdB w1.1 w1.2:=by ring
    _ = w1.1*Int.gcdA w1.1 w1.2+w1.2*Int.gcdB w1.1 w1.2:=by rw [q1,q0]
    _ = g:=v1.symm
    _ = g*1:=(mul_one g).symm
  exact mul_left_cancel₀ (ne_of_gt q4) w7
 obtain ⟨u,v,huv⟩:=v0;let f2:ℤ × ℤ:=(-v,u);have q2:e1.1*f2.2-e1.2*f2.1=1:=by dsimp [f2];linarith
 let a:ℤ:=w2.1*f2.2-w2.2*f2.1;let b:ℤ:=e1.1*w2.2-e1.2*w2.1
 have w4:w2.1=a*e1.1+b*f2.1:=by
  have:(e1.1*f2.2-e1.2*f2.1)*w2.1=a*e1.1+b*f2.1:=by dsimp [a,b];ring
  rw [q2,one_mul] at this;exact this
 have w3:w2.2=a*e1.2+b*f2.2:=by
  have:(e1.1*f2.2-e1.2*f2.1)*w2.2=a*e1.2+b*f2.2:=by dsimp [a,b];ring
  rw [q2,one_mul] at this;exact this
 have v4:b≠0:=by
  intro hb0;apply hdet;rw [← q1,← q0]
  have:(g*e1.1)*w2.2-(g*e1.2)*w2.1=g*b:=by dsimp [b];ring
  rw [this,hb0,mul_zero]
 let sgn:ℤ:=if 0 < b then 1 else -1;have q5:sgn*sgn=1:=by dsimp [sgn];split_ifs <;> norm_num
 let f2':ℤ × ℤ:=(sgn*f2.1,sgn*f2.2);let b':ℤ:=sgn*b;have q3:0 < b':=by dsimp [b',sgn];split_ifs with h <;> omega
 have hw2_1':w2.1=a*e1.1+b'*f2'.1:=by dsimp [b',f2'];rw [w4];linear_combination -b*f2.1*q5
 have hw2_2':w2.2=a*e1.2+b'*f2'.2:=by dsimp [b',f2'];rw [w3];linear_combination -b*f2.2*q5
 obtain ⟨q,hq⟩:=P8 a b' q3;let e2:ℤ × ℤ:=(f2'.1+q*e1.1,f2'.2+q*e1.2)
 have q6:∀ p:E × E,0<=N p:=by
  intro p;have h0:=hsmul 0 p;have w5:=hadd p (-p.1,-p.2);have q7:=hsmul (-1) p;simp only [zero_mul,abs_zero,neg_one_mul,abs_neg,abs_one,one_mul] at h0 q7;have w0:(p.1+-p.1,p.2+-p.2)=(0,0):=by simp
  rw [w0,q7] at w5;linarith
 have v3:N (e1.1,e1.2)<=1:=by
  have hgR:(0:E) < (g:E):=by exact_mod_cast q4
  have hg1:(1:E)<=(g:E):=by exact_mod_cast q4
  have h1:N (w1.1,w1.2)=(g:E)*N (e1.1,e1.2):=by
   have hm1:(w1.1:E)=(g:E)*(e1.1:E):=by exact_mod_cast q1.symm
   have hm2:(w1.2:E)=(g:E)*(e1.2:E):=by exact_mod_cast q0.symm
   rw [hm1,hm2,hsmul (g:E) (e1.1,e1.2),aop hgR]
  nlinarith [q6 (e1.1,e1.2)]
 have v2:N (e2.1,e2.2)<=3/2:=by
  have hbR:(0:E) < (b':E):=by exact_mod_cast q3
  have hb1:(1:E)<=(b':E):=by exact_mod_cast q3
  let t1:E:=((q:E)*(b':E)-(a:E))/(b':E);let t2:E:=1/(b':E)
  have q9:((e2.1:E),(e2.2:E)) = (t1*(e1.1:E)+t2*(w2.1:E),t1*(e1.2:E)+t2*(w2.2:E)):=by
   have h1:(w2.1:E)=(a:E)*(e1.1:E)+(b':E)*(f2'.1:E):=by exact_mod_cast hw2_1'
   have h2:(w2.2:E)=(a:E)*(e1.2:E)+(b':E)*(f2'.2:E):=by exact_mod_cast hw2_2'
   ext <;> dsimp [e2,t1,t2] <;> push_cast <;> field_simp [hbR.ne'] <;> linarith
  rw [q9];have v5:=hadd (t1*(e1.1:E),t1*(e1.2:E)) (t2*(w2.1:E),t2*(w2.2:E));have hs1:=hsmul t1 (e1.1,e1.2);have hs2:=hsmul t2 (w2.1,w2.2);have ht1:|t1| <= 1/2:=by dsimp [t1];rw [abs_div,aop hbR,div_le_iff₀ hbR];linarith
  have ht2:|t2| <= 1:=by dsimp [t2];rw [aop (by positivity),div_le_one hbR];exact hb1
  nlinarith [q6 (e1.1,e1.2),q6 (w2.1,w2.2)]
 refine ⟨e1,e2,?_,v3,v2⟩;have hd:e1.1*e2.2-e1.2*e2.1=sgn:=by dsimp [e2,f2'];linear_combination sgn*q2
 rw [hd];dsimp [sgn];split_ifs <;> simp
theorem B9 {p1 p2 A B:E} (hp1:0 < p1) (hp2:0 < p2)
  (hA:0 < A) (hB:0 < B)
  (S:Finset (ℤ × ℤ))
  (hS:∀ v∈S,|p1*(v.1:E)| <= A/\|p1*(v.1:E)-p2*(v.2:E)| <= B)
  (hrank:∃ w1∈S,∃ w2∈S,w1.1*w2.2-w1.2*w2.1≠0) :
  (S.card:E)<=100*A*B/(p1*p2):=by
 let N:E × E->E:=fun u=>max (|p1*u.1| / A) (|p1*u.1-p2*u.2| / B)
 have q8:∀ u v,N (u.1+v.1,u.2+v.2)<=N u+N v:=by
  intro u v;dsimp [N];apply max_le
  ·
    have h1:|p1*(u.1+v.1)| <= |p1*u.1| + |p1*v.1|:=by rw [mul_add];exact abs_add_le _ _
    have h2:|p1*(u.1+v.1)| / A <= |p1*u.1| / A + |p1*v.1| / A:=by rw [← add_div];exact dlr h1 hA.le
    linarith [lml (|p1*u.1| / A) (|p1*u.1-p2*u.2| / B),lml (|p1*v.1| / A) (|p1*v.1-p2*v.2| / B)]
  ·
    have h1:|p1*(u.1+v.1)-p2*(u.2+v.2)| <=
      |p1*u.1-p2*u.2| + |p1*v.1-p2*v.2|:=by
     have:p1*(u.1+v.1)-p2*(u.2+v.2) = (p1*u.1-p2*u.2)+(p1*v.1-p2*v.2):=by ring
     rw [this];exact abs_add_le _ _
    have h2:|p1*(u.1+v.1)-p2*(u.2+v.2)| / B <=
      |p1*u.1-p2*u.2| / B + |p1*v.1-p2*v.2| / B:=by
     rw [← add_div];exact dlr h1 hB.le
    linarith [lmr (|p1*u.1| / A) (|p1*u.1-p2*u.2| / B),lmr (|p1*v.1| / A) (|p1*v.1-p2*v.2| / B)]
 have q2:∀ (t:E) (u:E × E),N (t*u.1,t*u.2) = |t| * N u:=by
  intro t u;dsimp [N];have h1:|p1*(t*u.1)| / A = |t| * (|p1*u.1| / A):=by rw [show p1*(t*u.1)=t*(p1*u.1) by ring,abs_mul,mul_div_assoc]
  have h2:|p1*(t*u.1)-p2*(t*u.2)| / B = |t| * (|p1*u.1-p2*u.2| / B):=by
    rw [show p1*(t*u.1)-p2*(t*u.2)=t*(p1*u.1-p2*u.2) by ring,abs_mul,mul_div_assoc]
  rw [h1,h2,mul_max_of_nonneg _ _ (abs_nonneg t)]
 have hNS:∀ v∈S,N (v.1,v.2)<=1:=by
  intro v hv;dsimp [N];exact max_le ((div_le_one hA).mpr (hS v hv).1) ((div_le_one hB).mpr (hS v hv).2)
 obtain ⟨w1,hw1,w2,hw2,hdet⟩:=hrank;obtain ⟨e1,e2,hedet,hNe1,hNe2⟩ :=K8 N q8 q2 w1 w2 hdet (hNS w1 hw1) (hNS w2 hw2);let M:ℕ:=⌈max (2*p1/A) (2*p2/B)⌉₊+10;have q1:0 < M:=by dsimp [M];omega
 have hMR:(0:E) < (M:E):=by exact_mod_cast q1
 have hM1:2*p1/A<=(M:E):=by
  have h1:2*p1/A<=max (2*p1/A) (2*p2/B):=lml _ _;have h2:=Nat.le_ceil (max (2*p1/A) (2*p2/B));dsimp [M];push_cast;linarith
 have hM2:2*p2/B<=(M:E):=by
  have h1:2*p2/B<=max (2*p1/A) (2*p2/B):=lmr _ _;have h2:=Nat.le_ceil (max (2*p1/A) (2*p2/B));dsimp [M];push_cast;linarith
 let dom:=S×ˢ(rg M×ˢrg M)
 let φ:(ℤ × ℤ) × (ℕ × ℕ)->ℤ × ℤ:=fun t =>
  ((M:ℤ)*t.1.1+(t.2.1:ℤ)*e1.1+(t.2.2:ℤ)*e2.1,(M:ℤ)*t.1.2+(t.2.1:ℤ)*e1.2+(t.2.2:ℤ)*e2.2)
 have hφ_inj:Set.InjOn φ (dom:Set _):=by
  rintro ⟨v,i,j⟩ h1 ⟨v',i',j'⟩ h2 heq;simp only [dom,Finset.mem_coe,mpd,mrg] at h1 h2;have he1:=congrArg Prod.fst heq;have he2:=congrArg Prod.snd heq;dsimp [φ] at he1 he2
  have hdi:(M:ℤ)∣((i:ℤ)-(i':ℤ)):=by
    have q0:(e1.1*e2.2-e1.2*e2.1)*((i:ℤ)-(i':ℤ)) = (M:ℤ)*((v'.1-v.1)*e2.2-(v'.2-v.2)*e2.1):=by linear_combination e2.2*he1-e2.1*he2
    rcases hedet with hd | hd
    · rw [hd,one_mul] at q0;exact ⟨_,q0⟩
    ·
     rw [hd,neg_one_mul] at q0
     exact ⟨-((v'.1-v.1)*e2.2-(v'.2-v.2)*e2.1),by linarith⟩
  have hdj:(M:ℤ)∣((j:ℤ)-(j':ℤ)):=by
    have q0:(e1.1*e2.2-e1.2*e2.1)*((j:ℤ)-(j':ℤ)) = (M:ℤ)*(e1.1*(v'.2-v.2)-e1.2*(v'.1-v.1)):=by linear_combination e1.1*he2-e1.2*he1
    rcases hedet with hd | hd
    · rw [hd,one_mul] at q0;exact ⟨_,q0⟩
    ·
     rw [hd,neg_one_mul] at q0
     exact ⟨-(e1.1*(v'.2-v.2)-e1.2*(v'.1-v.1)),by linarith⟩
  have w0:i=i':=D2 h1.2.1 h2.2.1 hdi;have q9:j=j':=D2 h1.2.2 h2.2.2 hdj;subst w0;subst q9;have hv1:v.1=v'.1:=mul_left_cancel₀ (by exact_mod_cast q1.ne') (by linarith:(M:ℤ)*v.1=(M:ℤ)*v'.1)
  have hv2:v.2=v'.2:=mul_left_cancel₀ (by exact_mod_cast q1.ne') (by linarith:(M:ℤ)*v.2=(M:ℤ)*v'.2);exact Prod.ext (Prod.ext hv1 hv2) rfl
 have hφ_bd:∀ t∈dom,
    |p1*((φ t).1:E)| <= 4*(M:E)*A /\
    |p1*((φ t).1:E)-p2*((φ t).2:E)| <= 4*(M:E)*B:=by
  rintro ⟨v,i,j⟩ ht;simp only [dom,mpd,mrg] at ht;have hiM:(i:E)<=(M:E):=by exact_mod_cast ht.2.1.le
  have hjM:(j:E)<=(M:E):=by exact_mod_cast ht.2.2.le
  have hNφ:N ((φ (v,i,j)).1,(φ (v,i,j)).2)<=4*(M:E):=by
    have heq:(((φ (v,i,j)).1:E),((φ (v,i,j)).2:E)) = (((M:E)*(v.1:E)+(i:E)*(e1.1:E))+(j:E)*(e2.1:E),((M:E)*(v.2:E)+(i:E)*(e1.2:E))+(j:E)*(e2.2:E)):=by ext <;> dsimp [φ] <;> push_cast <;> ring
    rw [heq]
    have h1:=q8 ((M:E)*(v.1:E)+(i:E)*(e1.1:E),(M:E)*(v.2:E)+(i:E)*(e1.2:E))
           ((j:E)*(e2.1:E),(j:E)*(e2.2:E))
    have h2:=q8 ((M:E)*(v.1:E),(M:E)*(v.2:E))
           ((i:E)*(e1.1:E),(i:E)*(e1.2:E))
    have hsM:=q2 (M:E) (v.1,v.2);have hsi:=q2 (i:E) (e1.1,e1.2);have hsj:=q2 (j:E) (e2.1,e2.2);rw [aon hMR.le] at hsM;rw [aon (ncn i)] at hsi;rw [aon (ncn j)] at hsj;have hvN:=hNS v ht.1
    have w5:0<=N (e1.1,e1.2) :=ltr (div_nonneg (abs_nonneg _) hA.le) (lml _ _);have w4:0<=N (e2.1,e2.2) :=ltr (div_nonneg (abs_nonneg _) hA.le) (lml _ _);nlinarith
  exact ⟨(div_le_iff₀ hA).mp ((lml _ _).trans hNφ),(div_le_iff₀ hB).mp ((lmr _ _).trans hNφ)⟩
 let I1:=Finset.Icc ⌊-(4*(M:E)*A/p1)⌋ ⌈4*(M:E)*A/p1⌉
 let fiber:ℤ->Finset ℤ:=fun z1 =>
  Finset.Icc ⌊(p1*(z1:E)-4*(M:E)*B)/p2⌋
         ⌈(p1*(z1:E)+4*(M:E)*B)/p2⌉
 let box:=I1.sigma fiber
 have q6:(dom.image φ)⊆box.image (fun p=>(p.1,p.2)):=by
  intro z hz;rcases mim.mp hz with ⟨t,ht,rfl⟩;have hbd:=hφ_bd t ht;refine mim.mpr ⟨⟨(φ t).1,(φ t).2⟩,?_,rfl⟩;rw [Finset.mem_sigma];refine ⟨mfc.mpr ⟨?_,?_⟩,mfc.mpr ⟨?_,?_⟩⟩
  ·
    have hle:-(4*(M:E)*A/p1)<=((φ t).1:E):=by
     have:=(abs_le.mp hbd.1).1;rw [← neg_div,div_le_iff₀ hp1];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).1:E)<=4*(M:E)*A/p1:=by
     have:=(abs_le.mp hbd.1).2;rw [le_div_iff₀ hp1];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
  ·
    have hle:(p1*((φ t).1:E)-4*(M:E)*B)/p2<=((φ t).2:E):=by
     have:=(abs_le.mp hbd.2).2;rw [div_le_iff₀ hp2];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).2:E)<=(p1*((φ t).1:E)+4*(M:E)*B)/p2:=by
     have:=(abs_le.mp hbd.2).1;rw [le_div_iff₀ hp2];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
 have q4:(dom.card:E)=(S.card:E)*(M:E)^2:=by
  simp only [dom,card_product,card_range];push_cast;ring
 have q7:(I1.card:E)<=10*(M:E)*A/p1:=by
  have hlo:-(4*(M:E)*A/p1)<=4*(M:E)*A/p1:=by
    have:0<=4*(M:E)*A/p1:=by positivity
    linarith
  have h:=P9 (-(4*(M:E)*A/p1)) (4*(M:E)*A/p1) hlo
  have h2:(3:E)<=2*(M:E)*A/p1:=by
    rw [le_div_iff₀ hp1]
    have:2*p1<=(M:E)*A:=(div_le_iff₀ hA).mp hM1
    linarith
  have w6:4*(M:E)*A/p1 - -(4*(M:E)*A/p1)+2*(M:E)*A/p1 = 10*(M:E)*A/p1:=by ring
  change ((Finset.Icc ⌊-(4*(M:E)*A/p1)⌋ ⌈4*(M:E)*A/p1⌉).card:E)<=_;linarith
 have q3:∀ z1:ℤ,((fiber z1).card:E)<=10*(M:E)*B/p2:=by
  intro z1;have hlo:(p1*(z1:E)-4*(M:E)*B)/p2<=(p1*(z1:E)+4*(M:E)*B)/p2 :=dlr (by linarith [mul_nonneg hMR.le hB.le]) hp2.le;have h:=P9 _ _ hlo
  have w3:(p1*(z1:E)+4*(M:E)*B)/p2-(p1*(z1:E)-4*(M:E)*B)/p2 = 8*(M:E)*B/p2:=by ring
  rw [w3] at h
  have h2:(3:E)<=2*(M:E)*B/p2:=by
    rw [le_div_iff₀ hp2]
    have:2*p2<=(M:E)*B:=(div_le_iff₀ hB).mp hM2
    linarith
  have w6:8*(M:E)*B/p2+2*(M:E)*B/p2=10*(M:E)*B/p2:=by ring
  change ((Finset.Icc ⌊(p1*(z1:E)-4*(M:E)*B)/p2⌋
         ⌈(p1*(z1:E)+4*(M:E)*B)/p2⌉).card:E)<=_
  linarith
 have q5:(box.card:E)<=100*(M:E)^2*A*B/(p1*p2):=by
  rw [Finset.card_sigma,Nat.cast_sum]
  calc
    (∑ z1∈I1,((fiber z1).card:E))<=∑ _z1∈I1,(10*(M:E)*B/p2) :=sls (fun z1 _=>q3 z1)
    _ = (I1.card:E)*(10*(M:E)*B/p2):=by simp
    _ <= (10*(M:E)*A/p1)*(10*(M:E)*B/p2) :=mlr q7 (by positivity)
    _ = 100*(M:E)^2*A*B/(p1*p2):=by ring
 have hle:(S.card:E)*(M:E)^2<=(100*A*B/(p1*p2))*(M:E)^2:=by
  calc
    (S.card:E)*(M:E)^2=(dom.card:E):=q4.symm
    _ = ((dom.image φ).card:E):=by exact_mod_cast (Finset.card_image_iff.mpr hφ_inj).symm
    _ <= ((box.image (fun p=>(p.1,p.2))).card:E):=by exact_mod_cast clc q6
    _ <= (box.card:E):=by exact_mod_cast card_image_le
    _ <= 100*(M:E)^2*A*B/(p1*p2):=q5
    _ = (100*A*B/(p1*p2))*(M:E)^2:=by ring
 exact le_of_mul_le_mul_right hle (pow_pos hMR 2)
def D1 (u v w:ℤ × ℤ × ℤ):ℤ := u.1*(v.2.1*w.2.2-v.2.2*w.2.1) -
 u.2.1*(v.1*w.2.2-v.2.2*w.1) +
 u.2.2*(v.1*w.2.1-v.2.1*w.1)
lemma M4 (e1:ℤ × ℤ × ℤ)
  (hprim:Int.gcd (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2=1) :
  ∃ u2 u3:ℤ × ℤ × ℤ,D1 e1 u2 u3=1\/D1 e1 u2 u3=-1:=by
 let g:ℤ:=(Int.gcd e1.1 e1.2.1:ℤ)
 by_cases hg0:g=0
 ·
  have q1:Int.gcd e1.1 e1.2.1=0:=by dsimp [g] at hg0;exact_mod_cast hg0
  have ha0:e1.1=0:=(Int.gcd_eq_zero_iff.mp q1).1;have hb0:e1.2.1=0:=(Int.gcd_eq_zero_iff.mp q1).2;rw [q1] at hprim;have q9:e1.2.2.natAbs=1:=by simpa using hprim
  have hc:e1.2.2=1\/e1.2.2=-1:=Int.natAbs_eq_iff.mp q9;refine ⟨(1,0,0),(0,1,0),?_⟩;dsimp [D1];rw [ha0,hb0];simp [hc]
 ·
  have q0:0 < Int.gcd e1.1 e1.2.1 :=Nat.pos_of_ne_zero (fun h=>hg0 (by dsimp [g];exact_mod_cast h));have q8:0 < g:=by dsimp [g];exact_mod_cast q0
  let a':ℤ:=e1.1/g;let b':ℤ:=e1.2.1/g;have q6:g*a'=e1.1:=Int.mul_ediv_cancel' (Int.gcd_dvd_left e1.1 e1.2.1);have q5:g*b'=e1.2.1:=Int.mul_ediv_cancel' (Int.gcd_dvd_right e1.1 e1.2.1)
  have q3:IsCoprime a' b':=by
   have q4:=Int.gcd_eq_gcd_ab e1.1 e1.2.1;refine ⟨Int.gcdA e1.1 e1.2.1,Int.gcdB e1.1 e1.2.1,?_⟩
   have w0:g*(Int.gcdA e1.1 e1.2.1*a'+Int.gcdB e1.1 e1.2.1*b')=g*1:=by
    calc
     g*(Int.gcdA e1.1 e1.2.1*a'+Int.gcdB e1.1 e1.2.1*b')
       = (g*a')*Int.gcdA e1.1 e1.2.1+(g*b')*Int.gcdB e1.1 e1.2.1:=by ring
     _ = e1.1*Int.gcdA e1.1 e1.2.1+e1.2.1*Int.gcdB e1.1 e1.2.1:=by rw [q6,q5]
     _ = g:=q4.symm
     _ = g*1:=(mul_one g).symm
   exact mul_left_cancel₀ (ne_of_gt q8) w0
  obtain ⟨y,x_neg,hxy⟩:=q3;let x:ℤ:=-x_neg;have hxy':a'*y-b'*x=1:=by dsimp [x];linarith
  have q2:IsCoprime g e1.2.2:=by
   have q4:=Int.gcd_eq_gcd_ab g e1.2.2;have hgg:Int.gcd g e1.2.2=1:=hprim;rw [hgg] at q4;refine ⟨Int.gcdA g e1.2.2,Int.gcdB g e1.2.2,?_⟩
   calc
    Int.gcdA g e1.2.2*g+Int.gcdB g e1.2.2*e1.2.2
      = g*Int.gcdA g e1.2.2+e1.2.2*Int.gcdB g e1.2.2:=by ring
    _ = 1:=by simpa using q4.symm
  obtain ⟨s,r_neg,hrs⟩:=q2;let r:ℤ:=-r_neg;have hrs':g*s-e1.2.2*r=1:=by dsimp [r];linarith
  refine ⟨(x,y,0),(r*a',r*b',s),Or.inl ?_⟩;dsimp [D1];rw [← q6,← q5];have q7:g*a'*(y*s-0*(r*b'))-g*b'*(x*s-0*(r*a')) + e1.2.2*(x*(r*b')-y*(r*a'))=(g*s-e1.2.2*r)*(a'*y-b'*x):=by ring
  rw [q7,hrs',hxy',mul_one]
lemma P7 (N:E × E × E->E)
  (hadd:∀ u v,N (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)<=N u+N v)
  (hsmul:∀ (t:E) (u:E × E × E),N (t*u.1,t*u.2.1,t*u.2.2) = |t| * N u)
  (w1 w2:ℤ × ℤ × ℤ)
  (hli:w1.2.1*w2.2.2-w1.2.2*w2.2.1≠0 \/ w1.2.2*w2.1-w1.1*w2.2.2≠0 \/ w1.1*w2.2.1-w1.2.1*w2.1≠0)
  (hw1:N (w1.1,w1.2.1,w1.2.2)<=1) (hw2:N (w2.1,w2.2.1,w2.2.2)<=1) :
  ∃ e1 e2 f3:ℤ × ℤ × ℤ,(D1 e1 e2 f3=1\/D1 e1 e2 f3=-1) /\ (∃ g:ℤ,0 < g/\w1.1=g*e1.1/\w1.2.1=g*e1.2.1/\w1.2.2=g*e1.2.2) /\ (∃ a b:ℤ,0 < b/\w2.1=a*e1.1+b*e2.1 /\ w2.2.1=a*e1.2.1+b*e2.2.1/\w2.2.2=a*e1.2.2+b*e2.2.2) /\ N (e1.1,e1.2.1,e1.2.2)<=1/\N (e2.1,e2.2.1,e2.2.2)<=3/2:=by
 have v3:w1.1≠0\/w1.2.1≠0\/w1.2.2≠0:=by
  by_contra h;push Not at h;rcases h with ⟨h1,h2,h3⟩
  rw [h1,h2,h3] at hli;simp at hli
 let g12:ℕ:=Int.gcd w1.1 w1.2.1;let g:ℕ:=Int.gcd (g12:ℤ) w1.2.2
 have q4:0 < g:=by
  dsimp [g,g12];rcases v3 with h1 | h2 | h3
  ·
   have:(Int.gcd w1.1 w1.2.1:ℤ)≠0:=by exact_mod_cast (Int.gcd_pos_of_ne_zero_left w1.2.1 h1).ne'
   exact Int.gcd_pos_of_ne_zero_left w1.2.2 this
  ·
   have:(Int.gcd w1.1 w1.2.1:ℤ)≠0:=by exact_mod_cast (Int.gcd_pos_of_ne_zero_right w1.1 h2).ne'
   exact Int.gcd_pos_of_ne_zero_left w1.2.2 this
  · exact Int.gcd_pos_of_ne_zero_right _ h3
 let gZ:ℤ:=(g:ℤ);have q7:0 < gZ:=by dsimp [gZ];exact_mod_cast q4
 have v2:gZ∣(g12:ℤ):=Int.gcd_dvd_left (g12:ℤ) w1.2.2;have u8:gZ∣w1.1:=dvd_trans v2 (Int.gcd_dvd_left w1.1 w1.2.1);have u7:gZ∣w1.2.1:=dvd_trans v2 (Int.gcd_dvd_right w1.1 w1.2.1);have u6:gZ∣w1.2.2:=Int.gcd_dvd_right (g12:ℤ) w1.2.2
 let e1:ℤ × ℤ × ℤ:=(w1.1/gZ,w1.2.1/gZ,w1.2.2/gZ);have w5:gZ*e1.1=w1.1:=Int.mul_ediv_cancel' u8;have w4:gZ*e1.2.1=w1.2.1:=Int.mul_ediv_cancel' u7;have w3:gZ*e1.2.2=w1.2.2:=Int.mul_ediv_cancel' u6
 have v9:Int.gcd (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2=1:=by
  have u0:Int.gcd w1.1 w1.2.1=g*Int.gcd e1.1 e1.2.1:=by
   rw [← w5,← w4];dsimp [gZ];simpa using Int.gcd_mul_left (g:ℤ) e1.1 e1.2.1
  have z2:g=g*Int.gcd (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2:=by
   calc
    g=Int.gcd (Int.gcd w1.1 w1.2.1:ℤ) w1.2.2:=rfl
    _ = Int.gcd ((g:ℤ)*(Int.gcd e1.1 e1.2.1:ℤ)) ((g:ℤ)*e1.2.2):=by rw [u0,← w3];push_cast;rfl
    _ = g*Int.gcd (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2:=by simpa using Int.gcd_mul_left (g:ℤ) (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2
  exact Nat.eq_of_mul_eq_mul_left q4 (by omega)
 obtain ⟨u2,u3,hu_det⟩:=M4 e1 v9;let D:ℤ:=D1 e1 u2 u3;have q6:D*D=1:=by rcases hu_det with h | h <;> simp [D,h]
 let c1:ℤ:=D*D1 w2 u2 u3;let c2:ℤ:=D*D1 e1 w2 u3;let c3:ℤ:=D*D1 e1 u2 w2
 have w9:w2.1=c1*e1.1+c2*u2.1+c3*u3.1:=by
  have hcr:(D1 e1 u2 u3)*w2.1 = (D1 w2 u2 u3)*e1.1+(D1 e1 w2 u3)*u2.1+(D1 e1 u2 w2)*u3.1:=by dsimp [D1];ring
  dsimp [c1,c2,c3,D] at q6 ⊢
  linear_combination -w2.1*q6+D1 e1 u2 u3*hcr
 have w8:w2.2.1=c1*e1.2.1+c2*u2.2.1+c3*u3.2.1:=by
  have hcr:(D1 e1 u2 u3)*w2.2.1 = (D1 w2 u2 u3)*e1.2.1+(D1 e1 w2 u3)*u2.2.1+(D1 e1 u2 w2)*u3.2.1:=by dsimp [D1];ring
  dsimp [c1,c2,c3,D] at q6 ⊢
  linear_combination -w2.2.1*q6+D1 e1 u2 u3*hcr
 have w7:w2.2.2=c1*e1.2.2+c2*u2.2.2+c3*u3.2.2:=by
  have hcr:(D1 e1 u2 u3)*w2.2.2 = (D1 w2 u2 u3)*e1.2.2+(D1 e1 w2 u3)*u2.2.2+(D1 e1 u2 w2)*u3.2.2:=by dsimp [D1];ring
  dsimp [c1,c2,c3,D] at q6 ⊢
  linear_combination -w2.2.2*q6+D1 e1 u2 u3*hcr
 have v0:c2≠0\/c3≠0:=by
  by_contra h;push Not at h
  rw [h.1,h.2] at w9 w8 w7;simp only [zero_mul,add_zero] at w9 w8 w7;rw [← w5,← w4,← w3,w9,w8,w7] at hli;rcases hli with h1 | h2 | h3 <;> apply ‹_› <;> ring
 let b:ℤ:=(Int.gcd c2 c3:ℤ)
 have q5:0 < b:=by
  have u5:0 < Int.gcd c2 c3:=by
   rcases v0 with h2 | h3
   · exact Int.gcd_pos_of_ne_zero_left c3 h2
   · exact Int.gcd_pos_of_ne_zero_right c2 h3
  dsimp [b];exact_mod_cast u5
 let p2:ℤ:=c2/b;let p3:ℤ:=c3/b;have q1:b*p2=c2:=Int.mul_ediv_cancel' (Int.gcd_dvd_left c2 c3);have q0:b*p3=c3:=Int.mul_ediv_cancel' (Int.gcd_dvd_right c2 c3)
 have v7:IsCoprime p2 p3:=by
  have u9:=Int.gcd_eq_gcd_ab c2 c3;refine ⟨Int.gcdA c2 c3,Int.gcdB c2 c3,?_⟩
  have v4:b*(Int.gcdA c2 c3*p2+Int.gcdB c2 c3*p3)=b*1:=by
   calc
    b*(Int.gcdA c2 c3*p2+Int.gcdB c2 c3*p3)
        = (b*p2)*Int.gcdA c2 c3+(b*p3)*Int.gcdB c2 c3:=by ring
    _ = c2*Int.gcdA c2 c3+c3*Int.gcdB c2 c3:=by rw [q1,q0]
    _ = b:=u9.symm
    _ = b*1:=(mul_one b).symm
  exact mul_left_cancel₀ (ne_of_gt q5) v4
 obtain ⟨q3,q2_neg,hqp⟩:=v7;let q2:ℤ:=-q2_neg;have u1:p2*q3-p3*q2=1:=by dsimp [q2];linarith
 let f2:ℤ × ℤ × ℤ:=(p2*u2.1+p3*u3.1,p2*u2.2.1+p3*u3.2.1,p2*u2.2.2+p3*u3.2.2);let f3:ℤ × ℤ × ℤ:=(q2*u2.1+q3*u3.1,q2*u2.2.1+q3*u3.2.1,q2*u2.2.2+q3*u3.2.2);have w0:w2.1=c1*e1.1+b*f2.1:=by dsimp [f2];rw [w9,← q1,← q0];ring
 have q9:w2.2.1=c1*e1.2.1+b*f2.2.1:=by dsimp [f2];rw [w8,← q1,← q0];ring
 have q8:w2.2.2=c1*e1.2.2+b*f2.2.2:=by dsimp [f2];rw [w7,← q1,← q0];ring
 obtain ⟨q,hq⟩:=P8 c1 b q5;let e2:ℤ × ℤ × ℤ:=(f2.1+q*e1.1,f2.2.1+q*e1.2.1,f2.2.2+q*e1.2.2)
 have v6:D1 e1 e2 f3=D:=by
  have v4:D1 e1 e2 f3=(D1 e1 u2 u3)*(p2*q3-p3*q2):=by dsimp [D1,e2,f2,f3];ring
  rw [v4,u1,mul_one]
 have w6:∀ u:E × E × E,0<=N u:=by
  intro u;have h0:=hsmul 0 u;have u4:=hadd u (-u.1,-u.2.1,-u.2.2);have v1:=hsmul (-1) u;simp only [zero_mul,abs_zero,neg_one_mul,abs_neg,abs_one,one_mul] at h0 v1;have v8:(u.1+-u.1,u.2.1+-u.2.1,u.2.2+-u.2.2)=(0,0,0):=by simp
  rw [v8,v1] at u4;linarith
 have z1:N (e1.1,e1.2.1,e1.2.2)<=1:=by
  have hgR:(0:E) < (gZ:E):=by exact_mod_cast q7
  have hg1:(1:E)<=(gZ:E):=by exact_mod_cast q7
  have h1:N (w1.1,w1.2.1,w1.2.2)=(gZ:E)*N (e1.1,e1.2.1,e1.2.2):=by
   have hm1:(w1.1:E)=(gZ:E)*(e1.1:E):=by exact_mod_cast w5.symm
   have hm2:(w1.2.1:E)=(gZ:E)*(e1.2.1:E):=by exact_mod_cast w4.symm
   have hm3:(w1.2.2:E)=(gZ:E)*(e1.2.2:E):=by exact_mod_cast w3.symm
   rw [hm1,hm2,hm3,hsmul (gZ:E) (e1.1,e1.2.1,e1.2.2),aop hgR]
  nlinarith [w6 (e1.1,e1.2.1,e1.2.2)]
 have z0:N (e2.1,e2.2.1,e2.2.2)<=3/2:=by
  have hbR:(0:E) < (b:E):=by exact_mod_cast q5
  have hb1:(1:E)<=(b:E):=by exact_mod_cast q5
  let t1:E:=((q:E)*(b:E)-(c1:E))/(b:E);let t2:E:=1/(b:E)
  have v5:((e2.1:E),(e2.2.1:E),(e2.2.2:E)) = (t1*(e1.1:E)+t2*(w2.1:E),t1*(e1.2.1:E)+t2*(w2.2.1:E),t1*(e1.2.2:E)+t2*(w2.2.2:E)):=by
   have h1:(w2.1:E)=(c1:E)*(e1.1:E)+(b:E)*(f2.1:E):=by exact_mod_cast w0
   have h2:(w2.2.1:E)=(c1:E)*(e1.2.1:E)+(b:E)*(f2.2.1:E):=by exact_mod_cast q9
   have h3:(w2.2.2:E)=(c1:E)*(e1.2.2:E)+(b:E)*(f2.2.2:E):=by exact_mod_cast q8
   refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    dsimp [e2,t1,t2] <;> push_cast <;> field_simp [hbR.ne'] <;> linarith
  rw [v5]
  have z3:=hadd (t1*(e1.1:E),t1*(e1.2.1:E),t1*(e1.2.2:E))
         (t2*(w2.1:E),t2*(w2.2.1:E),t2*(w2.2.2:E))
  have hs1:=hsmul t1 (e1.1,e1.2.1,e1.2.2);have hs2:=hsmul t2 (w2.1,w2.2.1,w2.2.2);have ht1:|t1| <= 1/2:=by dsimp [t1];rw [abs_div,aop hbR,div_le_iff₀ hbR];linarith
  have ht2:|t2| <= 1:=by dsimp [t2];rw [aop (by positivity),div_le_one hbR];exact hb1
  nlinarith [w6 (e1.1,e1.2.1,e1.2.2),w6 (w2.1,w2.2.1,w2.2.2)]
 refine ⟨e1,e2,f3,?_,⟨gZ,q7,w5.symm,w4.symm,w3.symm⟩,⟨c1-b*q,b,q5,?_,?_,?_⟩,z1,z0⟩
 · rw [v6];exact hu_det
 · dsimp [e2];rw [w0];ring
 · dsimp [e2];rw [q9];ring
 · dsimp [e2];rw [q8];ring
lemma K7 (N:E × E × E->E)
  (hadd:∀ u v,N (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)<=N u+N v)
  (hsmul:∀ (t:E) (u:E × E × E),N (t*u.1,t*u.2.1,t*u.2.2) = |t| * N u)
  (w1 w2 w3:ℤ × ℤ × ℤ) (hdet:D1 w1 w2 w3≠0)
  (hw1:N (w1.1,w1.2.1,w1.2.2)<=1)
  (hw2:N (w2.1,w2.2.1,w2.2.2)<=1)
  (hw3:N (w3.1,w3.2.1,w3.2.2)<=1) :
  ∃ e1 e2 e3:ℤ × ℤ × ℤ,(D1 e1 e2 e3=1\/D1 e1 e2 e3=-1) /\ N (e1.1,e1.2.1,e1.2.2)<=1 /\ N (e2.1,e2.2.1,e2.2.2)<=3/2 /\ N (e3.1,e3.2.1,e3.2.2)<=9/4:=by
 have hli:w1.2.1*w2.2.2-w1.2.2*w2.2.1≠0 \/ w1.2.2*w2.1-w1.1*w2.2.2≠0 \/ w1.1*w2.2.1-w1.2.1*w2.1≠0:=by
  by_contra h;push Not at h;rcases h with ⟨h1,h2,h3⟩
  apply hdet
  have:D1 w1 w2 w3=w3.1*(w1.2.1*w2.2.2-w1.2.2*w2.2.1) + w3.2.1*(w1.2.2*w2.1-w1.1*w2.2.2) + w3.2.2*(w1.1*w2.2.1-w1.2.1*w2.1):=by dsimp [D1];ring
  rw [this,h1,h2,h3];ring
 obtain ⟨e1,e2,f3,hdet_f,hw1_rep,hw2_rep,hNe1,hNe2⟩ :=P7 N hadd hsmul w1 w2 hli hw1 hw2;let D:ℤ:=D1 e1 e2 f3;have q0:D*D=1:=by rcases hdet_f with h | h <;> simp [D,h]
 let d1:ℤ:=D*D1 w3 e2 f3;let d2:ℤ:=D*D1 e1 w3 f3;let d3:ℤ:=D*D1 e1 e2 w3
 have w0:w3.1=d1*e1.1+d2*e2.1+d3*f3.1:=by
  have hcr:(D1 e1 e2 f3)*w3.1 = (D1 w3 e2 f3)*e1.1+(D1 e1 w3 f3)*e2.1+(D1 e1 e2 w3)*f3.1:=by dsimp [D1];ring
  dsimp [d1,d2,d3,D] at q0 ⊢
  linear_combination -w3.1*q0+D1 e1 e2 f3*hcr
 have q9:w3.2.1=d1*e1.2.1+d2*e2.2.1+d3*f3.2.1:=by
  have hcr:(D1 e1 e2 f3)*w3.2.1 = (D1 w3 e2 f3)*e1.2.1+(D1 e1 w3 f3)*e2.2.1+(D1 e1 e2 w3)*f3.2.1:=by dsimp [D1];ring
  dsimp [d1,d2,d3,D] at q0 ⊢
  linear_combination -w3.2.1*q0+D1 e1 e2 f3*hcr
 have q8:w3.2.2=d1*e1.2.2+d2*e2.2.2+d3*f3.2.2:=by
  have hcr:(D1 e1 e2 f3)*w3.2.2 = (D1 w3 e2 f3)*e1.2.2+(D1 e1 w3 f3)*e2.2.2+(D1 e1 e2 w3)*f3.2.2:=by dsimp [D1];ring
  dsimp [d1,d2,d3,D] at q0 ⊢
  linear_combination -w3.2.2*q0+D1 e1 e2 f3*hcr
 have w7:d3≠0:=by
  intro hd0;apply hdet;obtain ⟨g,_,h11,h12,h13⟩:=hw1_rep;obtain ⟨a,b,_,h21,h22,h23⟩:=hw2_rep
  have w6:D1 e1 e2 w3=0:=by
    have:D*d3=D1 e1 e2 w3:=by dsimp [d3];linear_combination D1 e1 e2 w3*q0
    rw [hd0,mul_zero] at this;exact this.symm
  have w4:D1 w1 w2 w3=g*b*D1 e1 e2 w3:=by dsimp [D1];rw [h11,h12,h13,h21,h22,h23];ring
  rw [w4,w6,mul_zero]
 let sgn:ℤ:=if 0 < d3 then 1 else -1;have q1:sgn*sgn=1:=by dsimp [sgn];split_ifs <;> norm_num
 let f3':ℤ × ℤ × ℤ:=(sgn*f3.1,sgn*f3.2.1,sgn*f3.2.2);let c:ℤ:=sgn*d3;have q2:0 < c:=by dsimp [c,sgn];split_ifs with h <;> omega
 have hw3_1':w3.1=d1*e1.1+d2*e2.1+c*f3'.1:=by dsimp [c,f3'];rw [w0];linear_combination -d3*f3.1*q1
 have hw3_2':w3.2.1=d1*e1.2.1+d2*e2.2.1+c*f3'.2.1:=by dsimp [c,f3'];rw [q9];linear_combination -d3*f3.2.1*q1
 have hw3_3':w3.2.2=d1*e1.2.2+d2*e2.2.2+c*f3'.2.2:=by dsimp [c,f3'];rw [q8];linear_combination -d3*f3.2.2*q1
 obtain ⟨k1,hk1⟩:=P8 d1 c q2;obtain ⟨k2,hk2⟩:=P8 d2 c q2;let e3:ℤ × ℤ × ℤ := (f3'.1+k1*e1.1+k2*e2.1,f3'.2.1+k1*e1.2.1+k2*e2.2.1,f3'.2.2+k1*e1.2.2+k2*e2.2.2)
 have q4:D1 e1 e2 e3=sgn*D:=by dsimp [D1,e3,f3',D];ring
 have q3:∀ u:E × E × E,0<=N u:=by
  intro u;have h0:=hsmul 0 u;have w5:=hadd u (-u.1,-u.2.1,-u.2.2);have q5:=hsmul (-1) u;simp only [zero_mul,abs_zero,neg_one_mul,abs_neg,abs_one,one_mul] at h0 q5;have q7:(u.1+-u.1,u.2.1+-u.2.1,u.2.2+-u.2.2)=(0,0,0):=by simp
  rw [q7,q5] at w5;linarith
 have w8:N (e3.1,e3.2.1,e3.2.2)<=9/4:=by
  have hcR:(0:E) < (c:E):=by exact_mod_cast q2
  have hc1:(1:E)<=(c:E):=by exact_mod_cast q2
  let t1:E:=((k1:E)*(c:E)-(d1:E))/(c:E);let t2:E:=((k2:E)*(c:E)-(d2:E))/(c:E);let t3:E:=1/(c:E)
  have q6:((e3.1:E),(e3.2.1:E),(e3.2.2:E)) = ((t1*(e1.1:E)+t2*(e2.1:E))+t3*(w3.1:E),(t1*(e1.2.1:E)+t2*(e2.2.1:E))+t3*(w3.2.1:E),(t1*(e1.2.2:E)+t2*(e2.2.2:E))+t3*(w3.2.2:E)):=by
    have h1:(w3.1:E)=(d1:E)*(e1.1:E)+(d2:E)*(e2.1:E)+(c:E)*(f3'.1:E):=by exact_mod_cast hw3_1'
    have h2:(w3.2.1:E)=(d1:E)*(e1.2.1:E)+(d2:E)*(e2.2.1:E)+(c:E)*(f3'.2.1:E):=by exact_mod_cast hw3_2'
    have h3:(w3.2.2:E)=(d1:E)*(e1.2.2:E)+(d2:E)*(e2.2.2:E)+(c:E)*(f3'.2.2:E):=by exact_mod_cast hw3_3'
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
     dsimp [e3,t1,t2,t3] <;> push_cast <;> field_simp [hcR.ne'] <;> linarith
  rw [q6]
  have v0:=hadd (t1*(e1.1:E)+t2*(e2.1:E),t1*(e1.2.1:E)+t2*(e2.2.1:E),t1*(e1.2.2:E)+t2*(e2.2.2:E))
         (t3*(w3.1:E),t3*(w3.2.1:E),t3*(w3.2.2:E))
  have w9:=hadd (t1*(e1.1:E),t1*(e1.2.1:E),t1*(e1.2.2:E))
         (t2*(e2.1:E),t2*(e2.2.1:E),t2*(e2.2.2:E))
  have hs1:=hsmul t1 (e1.1,e1.2.1,e1.2.2);have hs2:=hsmul t2 (e2.1,e2.2.1,e2.2.2);have hs3:=hsmul t3 (w3.1,w3.2.1,w3.2.2);have ht1:|t1| <= 1/2:=by dsimp [t1];rw [abs_div,aop hcR,div_le_iff₀ hcR];linarith
  have ht2:|t2| <= 1/2:=by dsimp [t2];rw [abs_div,aop hcR,div_le_iff₀ hcR];linarith
  have ht3:|t3| <= 1:=by dsimp [t3];rw [aop (by positivity),div_le_one hcR];exact hc1
  nlinarith [q3 (e1.1,e1.2.1,e1.2.2),q3 (e2.1,e2.2.1,e2.2.2),q3 (w3.1,w3.2.1,w3.2.2)]
 refine ⟨e1,e2,e3,?_,hNe1,hNe2,w8⟩;rw [q4];rcases hdet_f with hD | hD <;> dsimp [sgn,D] at hD ⊢ <;> rw [hD] <;> split_ifs <;> simp
private lemma K3 {p1 p2 p3 A B:E} (hA:0 < A) (hB:0 < B) :
  let N:E × E × E->E:=fun u =>
   max (|p3*u.2.2| / A) (max (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
  (∀ u v,N (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)<=N u+N v) /\
  (∀ (t:E) (u:E × E × E),N (t*u.1,t*u.2.1,t*u.2.2) = |t| * N u):=by
 refine ⟨?_,?_⟩
 ·
  intro u v;refine max_le ?_ (max_le ?_ ?_)
  ·
   have h1:|p3*(u.2.2+v.2.2)| <= |p3*u.2.2| + |p3*v.2.2|:=by rw [mul_add];exact abs_add_le _ _
   have h2:=dlr h1 hA.le;rw [add_div] at h2;have hu:=lml (|p3*u.2.2| / A) (max (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B));have hv:=lml (|p3*v.2.2| / A) (max (|p2*v.2.1-p3*v.2.2| / B) (|p1*v.1-p3*v.2.2| / B))
   linarith
  ·
   have h1:|p2*(u.2.1+v.2.1)-p3*(u.2.2+v.2.2)| <=
     |p2*u.2.1-p3*u.2.2| + |p2*v.2.1-p3*v.2.2|:=by
    have:p2*(u.2.1+v.2.1)-p3*(u.2.2+v.2.2) = (p2*u.2.1-p3*u.2.2)+(p2*v.2.1-p3*v.2.2):=by ring
    rw [this];exact abs_add_le _ _
   have h2:=dlr h1 hB.le;rw [add_div] at h2
   have hu:=ltr (lml (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
    (lmr (|p3*u.2.2| / A) _)
   have hv:=ltr (lml (|p2*v.2.1-p3*v.2.2| / B) (|p1*v.1-p3*v.2.2| / B))
    (lmr (|p3*v.2.2| / A) _)
   linarith
  ·
   have h1:|p1*(u.1+v.1)-p3*(u.2.2+v.2.2)| <=
     |p1*u.1-p3*u.2.2| + |p1*v.1-p3*v.2.2|:=by
    have:p1*(u.1+v.1)-p3*(u.2.2+v.2.2) = (p1*u.1-p3*u.2.2)+(p1*v.1-p3*v.2.2):=by ring
    rw [this];exact abs_add_le _ _
   have h2:=dlr h1 hB.le;rw [add_div] at h2
   have hu:=ltr (lmr (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
    (lmr (|p3*u.2.2| / A) _)
   have hv:=ltr (lmr (|p2*v.2.1-p3*v.2.2| / B) (|p1*v.1-p3*v.2.2| / B))
    (lmr (|p3*v.2.2| / A) _)
   linarith
 ·
  intro t u;have h1:|p3*(t*u.2.2)| / A = |t| * (|p3*u.2.2| / A):=by rw [show p3*(t*u.2.2)=t*(p3*u.2.2) by ring,abs_mul,mul_div_assoc]
  have h2:|p2*(t*u.2.1)-p3*(t*u.2.2)| / B = |t| * (|p2*u.2.1-p3*u.2.2| / B):=by
   rw [show p2*(t*u.2.1)-p3*(t*u.2.2)=t*(p2*u.2.1-p3*u.2.2) by ring,abs_mul,mul_div_assoc]
  have h3:|p1*(t*u.1)-p3*(t*u.2.2)| / B = |t| * (|p1*u.1-p3*u.2.2| / B):=by
   rw [show p1*(t*u.1)-p3*(t*u.2.2)=t*(p1*u.1-p3*u.2.2) by ring,abs_mul,mul_div_assoc]
  dsimp only;rw [h1,h2,h3,mul_max_of_nonneg _ _ (abs_nonneg t),mul_max_of_nonneg _ _ (abs_nonneg t)]
theorem B8 {p1 p2 p3 A B:E}
  (hp1:0 < p1) (hp2:0 < p2) (hp3:0 < p3) (hA:0 < A) (hB:0 < B)
  (S:Finset (ℤ × ℤ × ℤ))
  (hS:∀ v∈S,|p3*(v.2.2:E)| <= A /\
         |p2*(v.2.1:E)-p3*(v.2.2:E)| <= B /\
         |p1*(v.1:E)-p3*(v.2.2:E)| <= B)
  (hrank:∃ w1∈S,∃ w2∈S,∃ w3∈S,D1 w1 w2 w3≠0) :
  (S.card:E)<=3000*A*B^2/(p1*p2*p3):=by
 let N:E × E × E->E:=fun u =>
  max (|p3*u.2.2| / A) (max (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
 obtain ⟨hadd,hsmul⟩:=K3 (p1:=p1) (p2:=p2) (p3:=p3) hA hB
 have hNS:∀ v∈S,N (v.1,v.2.1,v.2.2)<=1:=by
  intro v hv;dsimp [N]
  exact max_le ((div_le_one hA).mpr (hS v hv).1)
    (max_le ((div_le_one hB).mpr (hS v hv).2.1) ((div_le_one hB).mpr (hS v hv).2.2))
 obtain ⟨w1,hw1,w2,hw2,w3,hw3,hdet⟩:=hrank;obtain ⟨e1,e2,e3,hedet,hNe1,hNe2,hNe3⟩ :=K7 N hadd hsmul w1 w2 w3 hdet (hNS w1 hw1) (hNS w2 hw2) (hNS w3 hw3);let M:ℕ:=⌈max (2*p3/A) (max (2*p2/B) (2*p1/B))⌉₊+10
 have q1:0 < M:=by dsimp [M];omega
 have hMR:(0:E) < (M:E):=by exact_mod_cast q1
 have hM3:2*p3/A<=(M:E):=by
  have h1:=lml (2*p3/A) (max (2*p2/B) (2*p1/B));have h2:=Nat.le_ceil (max (2*p3/A) (max (2*p2/B) (2*p1/B)));dsimp [M];push_cast;linarith
 have hM2:2*p2/B<=(M:E):=by
  have h1:=ltr (lml (2*p2/B) (2*p1/B)) (lmr (2*p3/A) _);have h2:=Nat.le_ceil (max (2*p3/A) (max (2*p2/B) (2*p1/B)));dsimp [M];push_cast;linarith
 have hM1:2*p1/B<=(M:E):=by
  have h1:=ltr (lmr (2*p2/B) (2*p1/B)) (lmr (2*p3/A) _);have h2:=Nat.le_ceil (max (2*p3/A) (max (2*p2/B) (2*p1/B)));dsimp [M];push_cast;linarith
 let dom:=S×ˢ(rg M×ˢ(rg M×ˢrg M))
 let φ:(ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ)->ℤ × ℤ × ℤ:=fun t =>
  ((M:ℤ)*t.1.1+(t.2.1:ℤ)*e1.1+(t.2.2.1:ℤ)*e2.1+(t.2.2.2:ℤ)*e3.1,(M:ℤ)*t.1.2.1+(t.2.1:ℤ)*e1.2.1+(t.2.2.1:ℤ)*e2.2.1+(t.2.2.2:ℤ)*e3.2.1,(M:ℤ)*t.1.2.2+(t.2.1:ℤ)*e1.2.2+(t.2.2.1:ℤ)*e2.2.2+(t.2.2.2:ℤ)*e3.2.2)
 have hφ_inj:Set.InjOn φ (dom:Set _):=by
  rintro ⟨v,i,j,k⟩ h1 ⟨v',i',j',k'⟩ h2 heq;simp only [dom,Finset.mem_coe,mpd,mrg] at h1 h2;have he1:=congrArg Prod.fst heq;have he2:=congrArg (fun x=>x.2.1) heq;have he3:=congrArg (fun x=>x.2.2) heq;dsimp [φ] at he1 he2 he3
  let dv:ℤ × ℤ × ℤ:=(v'.1-v.1,v'.2.1-v.2.1,v'.2.2-v.2.2)
  have hdi:(M:ℤ)∣((i:ℤ)-(i':ℤ)):=by
    have q0:D1 e1 e2 e3*((i:ℤ)-(i':ℤ))=(M:ℤ)*D1 dv e2 e3:=by
     dsimp [D1,dv]
     linear_combination (e2.2.1*e3.2.2-e2.2.2*e3.2.1)*he1 -
      (e2.1*e3.2.2-e2.2.2*e3.1)*he2+(e2.1*e3.2.1-e2.2.1*e3.1)*he3
    rcases hedet with hd | hd
    · rw [hd,one_mul] at q0;exact ⟨_,q0⟩
    · rw [hd,neg_one_mul] at q0;exact ⟨-D1 dv e2 e3,by linarith⟩
  have hdj:(M:ℤ)∣((j:ℤ)-(j':ℤ)):=by
    have q0:D1 e1 e2 e3*((j:ℤ)-(j':ℤ))=(M:ℤ)*D1 e1 dv e3:=by
     dsimp [D1,dv]
     linear_combination -(e1.2.1*e3.2.2-e1.2.2*e3.2.1)*he1 + (e1.1*e3.2.2-e1.2.2*e3.1)*he2-(e1.1*e3.2.1-e1.2.1*e3.1)*he3
    rcases hedet with hd | hd
    · rw [hd,one_mul] at q0;exact ⟨_,q0⟩
    · rw [hd,neg_one_mul] at q0;exact ⟨-D1 e1 dv e3,by linarith⟩
  have hdk:(M:ℤ)∣((k:ℤ)-(k':ℤ)):=by
    have q0:D1 e1 e2 e3*((k:ℤ)-(k':ℤ))=(M:ℤ)*D1 e1 e2 dv:=by
     dsimp [D1,dv]
     linear_combination (e1.2.1*e2.2.2-e1.2.2*e2.2.1)*he1 -
      (e1.1*e2.2.2-e1.2.2*e2.1)*he2+(e1.1*e2.2.1-e1.2.1*e2.1)*he3
    rcases hedet with hd | hd
    · rw [hd,one_mul] at q0;exact ⟨_,q0⟩
    · rw [hd,neg_one_mul] at q0;exact ⟨-D1 e1 e2 dv,by linarith⟩
  have w4:i=i':=D2 h1.2.1 h2.2.1 hdi;have w0:j=j':=D2 h1.2.2.1 h2.2.2.1 hdj;have q9:k=k':=D2 h1.2.2.2 h2.2.2.2 hdk;subst w4;subst w0;subst q9
  have hv1:v.1=v'.1:=mul_left_cancel₀ (by exact_mod_cast q1.ne') (by linarith:(M:ℤ)*v.1=(M:ℤ)*v'.1);have hv2:v.2.1=v'.2.1:=mul_left_cancel₀ (by exact_mod_cast q1.ne') (by linarith:(M:ℤ)*v.2.1=(M:ℤ)*v'.2.1)
  have hv3:v.2.2=v'.2.2:=mul_left_cancel₀ (by exact_mod_cast q1.ne') (by linarith:(M:ℤ)*v.2.2=(M:ℤ)*v'.2.2);exact Prod.ext (Prod.ext hv1 (Prod.ext hv2 hv3)) rfl
 have hφ_bd:∀ t∈dom,
    |p3*((φ t).2.2:E)| <= 6*(M:E)*A /\
    |p2*((φ t).2.1:E)-p3*((φ t).2.2:E)| <= 6*(M:E)*B /\
    |p1*((φ t).1:E)-p3*((φ t).2.2:E)| <= 6*(M:E)*B:=by
  rintro ⟨v,i,j,k⟩ ht;simp only [dom,mpd,mrg] at ht;have hiM:(i:E)<=(M:E):=by exact_mod_cast ht.2.1.le
  have hjM:(j:E)<=(M:E):=by exact_mod_cast ht.2.2.1.le
  have hkM:(k:E)<=(M:E):=by exact_mod_cast ht.2.2.2.le
  have hNφ:N ((φ (v,i,j,k)).1,(φ (v,i,j,k)).2.1,(φ (v,i,j,k)).2.2)<=6*(M:E):=by
    have heq:(((φ (v,i,j,k)).1:E),((φ (v,i,j,k)).2.1:E),((φ (v,i,j,k)).2.2:E)) = ((((M:E)*(v.1:E)+(i:E)*(e1.1:E))+(j:E)*(e2.1:E))+(k:E)*(e3.1:E),(((M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E))+(j:E)*(e2.2.1:E))+(k:E)*(e3.2.1:E),(((M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))+(j:E)*(e2.2.2:E))+(k:E)*(e3.2.2:E)):=by
     refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [φ] <;> push_cast <;> ring
    rw [heq]
    have h1:=hadd (((M:E)*(v.1:E)+(i:E)*(e1.1:E))+(j:E)*(e2.1:E),((M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E))+(j:E)*(e2.2.1:E),((M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))+(j:E)*(e2.2.2:E))
          ((k:E)*(e3.1:E),(k:E)*(e3.2.1:E),(k:E)*(e3.2.2:E))
    have h2:=hadd ((M:E)*(v.1:E)+(i:E)*(e1.1:E),(M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E),(M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))
          ((j:E)*(e2.1:E),(j:E)*(e2.2.1:E),(j:E)*(e2.2.2:E))
    have h3:=hadd ((M:E)*(v.1:E),(M:E)*(v.2.1:E),(M:E)*(v.2.2:E))
          ((i:E)*(e1.1:E),(i:E)*(e1.2.1:E),(i:E)*(e1.2.2:E))
    have hsM:=hsmul (M:E) (v.1,v.2.1,v.2.2);have hsi:=hsmul (i:E) (e1.1,e1.2.1,e1.2.2);have hsj:=hsmul (j:E) (e2.1,e2.2.1,e2.2.2);have hsk:=hsmul (k:E) (e3.1,e3.2.1,e3.2.2);rw [aon hMR.le] at hsM;rw [aon (ncn i)] at hsi
    rw [aon (ncn j)] at hsj;rw [aon (ncn k)] at hsk;have hnn:∀ u,0<=N u:=fun u=>ltr (div_nonneg (abs_nonneg _) hA.le) (lml _ _);have hvN:=hNS v ht.1
    nlinarith [hnn (e1.1,e1.2.1,e1.2.2),hnn (e2.1,e2.2.1,e2.2.2),hnn (e3.1,e3.2.1,e3.2.2)]
  exact ⟨(div_le_iff₀ hA).mp ((lml _ _).trans hNφ),(div_le_iff₀ hB).mp ((ltr (lml _ _) (lmr _ _)).trans hNφ),(div_le_iff₀ hB).mp ((ltr (lmr _ _) (lmr _ _)).trans hNφ)⟩
 let I3:=Finset.Icc ⌊-(6*(M:E)*A/p3)⌋ ⌈6*(M:E)*A/p3⌉
 let F2:ℤ->Finset ℤ:=fun z3 =>
  Finset.Icc ⌊(p3*(z3:E)-6*(M:E)*B)/p2⌋ ⌈(p3*(z3:E)+6*(M:E)*B)/p2⌉
 let F1:ℤ->Finset ℤ:=fun z3 =>
  Finset.Icc ⌊(p3*(z3:E)-6*(M:E)*B)/p1⌋ ⌈(p3*(z3:E)+6*(M:E)*B)/p1⌉
 let box:=I3.sigma (fun z3=>F1 z3×ˢF2 z3)
 have q4:(dom.image φ)⊆box.image (fun p=>(p.2.1,p.2.2,p.1)):=by
  intro z hz;rcases mim.mp hz with ⟨t,ht,rfl⟩;have hbd:=hφ_bd t ht;refine mim.mpr ⟨⟨(φ t).2.2,((φ t).1,(φ t).2.1)⟩,?_,rfl⟩;rw [Finset.mem_sigma,mpd]
  refine ⟨mfc.mpr ⟨?_,?_⟩,mfc.mpr ⟨?_,?_⟩,mfc.mpr ⟨?_,?_⟩⟩
  ·
    have hle:-(6*(M:E)*A/p3)<=((φ t).2.2:E):=by
     have:=(abs_le.mp hbd.1).1;rw [← neg_div,div_le_iff₀ hp3];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).2.2:E)<=6*(M:E)*A/p3:=by
     have:=(abs_le.mp hbd.1).2;rw [le_div_iff₀ hp3];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
  ·
    have hle:(p3*((φ t).2.2:E)-6*(M:E)*B)/p1<=((φ t).1:E):=by
     have:=(abs_le.mp hbd.2.2).1;rw [div_le_iff₀ hp1];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).1:E)<=(p3*((φ t).2.2:E)+6*(M:E)*B)/p1:=by
     have:=(abs_le.mp hbd.2.2).2;rw [le_div_iff₀ hp1];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
  ·
    have hle:(p3*((φ t).2.2:E)-6*(M:E)*B)/p2<=((φ t).2.1:E):=by
     have:=(abs_le.mp hbd.2.1).1;rw [div_le_iff₀ hp2];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).2.1:E)<=(p3*((φ t).2.2:E)+6*(M:E)*B)/p2:=by
     have:=(abs_le.mp hbd.2.1).2;rw [le_div_iff₀ hp2];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
 have q5:(I3.card:E)<=14*(M:E)*A/p3:=by
  have hlo:-(6*(M:E)*A/p3)<=6*(M:E)*A/p3:=by
    have:0<=6*(M:E)*A/p3:=by positivity
    linarith
  have h:=P9 (-(6*(M:E)*A/p3)) (6*(M:E)*A/p3) hlo;have h2:(3:E)<=2*(M:E)*A/p3:=by rw [le_div_iff₀ hp3];have:=(div_le_iff₀ hA).mp hM3;linarith
  have q8:6*(M:E)*A/p3 - -(6*(M:E)*A/p3)+2*(M:E)*A/p3 = 14*(M:E)*A/p3:=by ring
  change ((Finset.Icc ⌊-(6*(M:E)*A/p3)⌋ ⌈6*(M:E)*A/p3⌉).card:E)<=_;linarith
 have q6:∀ z3:ℤ,((F2 z3).card:E)<=14*(M:E)*B/p2:=by
  intro z3;have hlo:(p3*(z3:E)-6*(M:E)*B)/p2<=(p3*(z3:E)+6*(M:E)*B)/p2 :=dlr (by linarith [mul_nonneg hMR.le hB.le]) hp2.le;have h:=P9 _ _ hlo
  have hd:(p3*(z3:E)+6*(M:E)*B)/p2-(p3*(z3:E)-6*(M:E)*B)/p2 = 12*(M:E)*B/p2:=by ring
  rw [hd] at h;have h2:(3:E)<=2*(M:E)*B/p2:=by rw [le_div_iff₀ hp2];have:=(div_le_iff₀ hB).mp hM2;linarith
  have q8:12*(M:E)*B/p2+2*(M:E)*B/p2=14*(M:E)*B/p2:=by ring
  change ((Finset.Icc ⌊(p3*(z3:E)-6*(M:E)*B)/p2⌋
        ⌈(p3*(z3:E)+6*(M:E)*B)/p2⌉).card:E)<=_
  linarith
 have q7:∀ z3:ℤ,((F1 z3).card:E)<=14*(M:E)*B/p1:=by
  intro z3;have hlo:(p3*(z3:E)-6*(M:E)*B)/p1<=(p3*(z3:E)+6*(M:E)*B)/p1 :=dlr (by linarith [mul_nonneg hMR.le hB.le]) hp1.le;have h:=P9 _ _ hlo
  have hd:(p3*(z3:E)+6*(M:E)*B)/p1-(p3*(z3:E)-6*(M:E)*B)/p1 = 12*(M:E)*B/p1:=by ring
  rw [hd] at h;have h2:(3:E)<=2*(M:E)*B/p1:=by rw [le_div_iff₀ hp1];have:=(div_le_iff₀ hB).mp hM1;linarith
  have q8:12*(M:E)*B/p1+2*(M:E)*B/p1=14*(M:E)*B/p1:=by ring
  change ((Finset.Icc ⌊(p3*(z3:E)-6*(M:E)*B)/p1⌋
        ⌈(p3*(z3:E)+6*(M:E)*B)/p1⌉).card:E)<=_
  linarith
 have q3:(box.card:E)<=3000*(M:E)^3*A*B^2/(p1*p2*p3):=by
  rw [Finset.card_sigma,Nat.cast_sum]
  calc
    (∑ z3∈I3,(((F1 z3×ˢF2 z3).card:ℕ):E))
      <= ∑ _z3∈I3,((14*(M:E)*B/p1)*(14*(M:E)*B/p2)):=by
     apply sls;intro z3 _;rw [card_product,Nat.cast_mul];exact mul_le_mul (q7 z3) (q6 z3) (ncn _) (by positivity)
    _ = (I3.card:E)*((14*(M:E)*B/p1)*(14*(M:E)*B/p2)):=by simp
    _ <= (14*(M:E)*A/p3)*((14*(M:E)*B/p1)*(14*(M:E)*B/p2)) :=mlr q5 (by positivity)
    _ = 2744*((M:E)^3*A*B^2/(p1*p2*p3)):=by ring
    _ <= 3000*((M:E)^3*A*B^2/(p1*p2*p3)):=by
     have:0<=(M:E)^3*A*B^2/(p1*p2*p3):=by positivity
     linarith
    _ = 3000*(M:E)^3*A*B^2/(p1*p2*p3):=by ring
 have q2:(dom.card:E)=(S.card:E)*(M:E)^3:=by
  simp only [dom,card_product,card_range];push_cast;ring
 have hle:(S.card:E)*(M:E)^3<=(3000*A*B^2/(p1*p2*p3))*(M:E)^3:=by
  calc
    (S.card:E)*(M:E)^3=(dom.card:E):=q2.symm
    _ = ((dom.image φ).card:E):=by exact_mod_cast (Finset.card_image_iff.mpr hφ_inj).symm
    _ <= ((box.image (fun p=>(p.2.1,p.2.2,p.1))).card:E) := by exact_mod_cast clc q4
    _ <= (box.card:E):=by exact_mod_cast card_image_le
    _ <= 3000*(M:E)^3*A*B^2/(p1*p2*p3):=q3
    _ = (3000*A*B^2/(p1*p2*p3))*(M:E)^3:=by ring
 exact le_of_mul_le_mul_right hle (pow_pos hMR 3)
theorem B4 {p1 p2 p3 A B:E}
  (_hp1:0 < p1) (hp2:0 < p2) (hp3:0 < p3) (hA:0 < A) (hB:0 < B)
  (a1 a2 a3:ℤ) (ha1:a1≠0) (hprim:Int.gcd (Int.gcd a1 a2:ℤ) a3=1)
  (S:Finset (ℤ × ℤ × ℤ))
  (hplane:∀ v∈S,a1*v.1+a2*v.2.1+a3*v.2.2=0)
  (hS:∀ v∈S,|p3*(v.2.2:E)| <= A /\
           |p2*(v.2.1:E)-p3*(v.2.2:E)| <= B /\
           |p1*(v.1:E)-p3*(v.2.2:E)| <= B)
  (hrank:∃ w1∈S,∃ w2∈S,w1.2.1*w2.2.2-w1.2.2*w2.2.1≠0 \/ w1.2.2*w2.1-w1.1*w2.2.2≠0 \/ w1.1*w2.2.1-w1.2.1*w2.1≠0) :
  (S.card:E)<=100*A*B/(p2*p3 * |(a1:E)|):=by
 let N:E × E × E->E:=fun u =>
  max (|p3*u.2.2| / A) (max (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
 obtain ⟨hadd,hsmul⟩:=K3 (p1:=p1) (p2:=p2) (p3:=p3) hA hB
 have hNS:∀ v∈S,N (v.1,v.2.1,v.2.2)<=1:=by
  intro v hv;dsimp [N]
  exact max_le ((div_le_one hA).mpr (hS v hv).1)
    (max_le ((div_le_one hB).mpr (hS v hv).2.1) ((div_le_one hB).mpr (hS v hv).2.2))
 obtain ⟨w1,hw1,w2,hw2,hli⟩:=hrank;obtain ⟨e1,e2,f3,hdet_f,⟨g,hg_pos,hw1_1,hw1_2,hw1_3⟩,⟨ca,cb,hcb_pos,hw2_1,hw2_2,hw2_3⟩,hNe1,hNe2⟩ :=P7 N hadd hsmul w1 w2 hli (hNS w1 hw1) (hNS w2 hw2)
 have q2:a1*e1.1+a2*e1.2.1+a3*e1.2.2=0:=by
  have hp:=hplane w1 hw1;rw [hw1_1,hw1_2,hw1_3] at hp
  have:g*(a1*e1.1+a2*e1.2.1+a3*e1.2.2)=0:=by linarith
  exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hg_pos)
 have w3:a1*e2.1+a2*e2.2.1+a3*e2.2.2=0:=by
  have hp:=hplane w2 hw2;rw [hw2_1,hw2_2,hw2_3] at hp
  have:cb*(a1*e2.1+a2*e2.2.1+a3*e2.2.2)=0:=by linear_combination hp-ca*q2
  exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hcb_pos)
 let g12:ℤ:=(Int.gcd a1 a2:ℤ);have q1:0 < g12:=by dsimp [g12];exact_mod_cast Int.gcd_pos_of_ne_zero_left a2 ha1
 let a1abs:ℤ:=|a1|;have v7:0 < a1abs:=abs_pos.mpr ha1
 have q0:g12∣a1abs:=by
  dsimp [a1abs,g12];rcases le_or_gt 0 a1 with h | h
  · rw [aon h];exact Int.gcd_dvd_left a1 a2
  · rw [abs_of_neg h];exact (Int.gcd_dvd_left a1 a2).neg_right
 let m2:ℤ:=a1abs/g12;have q3:g12*m2=a1abs:=Int.mul_ediv_cancel' q0;have q9:0 < m2:=by nlinarith
 let a2':ℤ:=a2/g12;have q7:g12*a2'=a2:=Int.mul_ediv_cancel' (Int.gcd_dvd_right a1 a2)
 have w4:IsCoprime a2' m2:=by
  have v4:=Int.gcd_eq_gcd_ab a1 a2;let sgn1:ℤ:=if 0<=a1 then 1 else -1
  have w0:sgn1*a1abs=a1:=by
    dsimp [sgn1,a1abs];split_ifs with h
    · rw [aon h];ring
    · rw [abs_of_neg (lt_of_not_ge h)];ring
  refine ⟨Int.gcdB a1 a2,sgn1*Int.gcdA a1 a2,?_⟩
  have v5:g12*(Int.gcdB a1 a2*a2'+sgn1*Int.gcdA a1 a2*m2)=g12*1:=by
    calc
     g12*(Int.gcdB a1 a2*a2'+sgn1*Int.gcdA a1 a2*m2)
        = (g12*a2')*Int.gcdB a1 a2+(sgn1*(g12*m2))*Int.gcdA a1 a2:=by ring
     _ = a2*Int.gcdB a1 a2+a1*Int.gcdA a1 a2:=by rw [q7,q3,w0]
     _ = g12:=by linarith [v4]
     _ = g12*1:=(mul_one g12).symm
  exact mul_left_cancel₀ (ne_of_gt q1) v5
 have q6:IsCoprime g12 a3:=by
  have v4:=Int.gcd_eq_gcd_ab g12 a3;have hgg:Int.gcd g12 a3=1:=hprim;rw [hgg] at v4;refine ⟨Int.gcdA g12 a3,Int.gcdB g12 a3,?_⟩
  calc
    Int.gcdA g12 a3*g12+Int.gcdB g12 a3*a3
      = g12*Int.gcdA g12 a3+a3*Int.gcdB g12 a3:=by ring
    _ = 1:=by simpa using v4.symm
 let M:ℕ:=⌈max (2*p3*(g12:E)/A) (2*p2*(m2:E)/B)⌉₊+10;have q5:0 < M:=by dsimp [M];omega
 have hMR:(0:E) < (M:E):=by exact_mod_cast q5
 have hM3:2*p3*(g12:E)/A<=(M:E):=by
  have h1:=lml (2*p3*(g12:E)/A) (2*p2*(m2:E)/B);have h2:=Nat.le_ceil (max (2*p3*(g12:E)/A) (2*p2*(m2:E)/B));dsimp [M];push_cast;linarith
 have hM2:2*p2*(m2:E)/B<=(M:E):=by
  have h1:=lmr (2*p3*(g12:E)/A) (2*p2*(m2:E)/B);have h2:=Nat.le_ceil (max (2*p3*(g12:E)/A) (2*p2*(m2:E)/B));dsimp [M];push_cast;linarith
 let dom:=S×ˢ(rg M×ˢrg M)
 let φ3:(ℤ × ℤ × ℤ) × (ℕ × ℕ)->ℤ × ℤ × ℤ:=fun t =>
  ((M:ℤ)*t.1.1+(t.2.1:ℤ)*e1.1+(t.2.2:ℤ)*e2.1,(M:ℤ)*t.1.2.1+(t.2.1:ℤ)*e1.2.1+(t.2.2:ℤ)*e2.2.1,(M:ℤ)*t.1.2.2+(t.2.1:ℤ)*e1.2.2+(t.2.2:ℤ)*e2.2.2)
 let φ:(ℤ × ℤ × ℤ) × (ℕ × ℕ)->ℤ × ℤ:=fun t=>((φ3 t).2.1,(φ3 t).2.2)
 have hφ3_plane:∀ t∈dom,a1*(φ3 t).1+a2*(φ3 t).2.1+a3*(φ3 t).2.2=0:=by
  rintro ⟨v,i,j⟩ ht;have hv:=hplane v (mpd.mp ht).1;dsimp [φ3]
  linear_combination (M:ℤ)*hv+(i:ℤ)*q2+(j:ℤ)*w3
 have hφ_inj:Set.InjOn φ (dom:Set _):=by
  rintro ⟨v,i,j⟩ h1 ⟨v',i',j'⟩ h2 heq;have h1':=h1;have h2':=h2;simp only [dom,Finset.mem_coe,mpd,mrg] at h1 h2;have he2:=congrArg Prod.fst heq;have he3:=congrArg Prod.snd heq;dsimp [φ] at he2 he3;have u3:=hφ3_plane (v,i,j) h1'
  have u2:=hφ3_plane (v',i',j') h2'
  have he1:(φ3 (v,i,j)).1=(φ3 (v',i',j')).1:=by
    have:a1*((φ3 (v,i,j)).1-(φ3 (v',i',j')).1)=0:=by linear_combination u3-u2-a2*he2-a3*he3
    have hsub:=(mul_eq_zero.mp this).resolve_left ha1;linarith
  dsimp [φ3] at he1 he2 he3;let dv:ℤ × ℤ × ℤ:=(v'.1-v.1,v'.2.1-v.2.1,v'.2.2-v.2.2)
  have hdi:(M:ℤ)∣((i:ℤ)-(i':ℤ)):=by
    have q8:D1 e1 e2 f3*((i:ℤ)-(i':ℤ))=(M:ℤ)*D1 dv e2 f3:=by
     dsimp [D1,dv]
     linear_combination (e2.2.1*f3.2.2-e2.2.2*f3.2.1)*he1 -
      (e2.1*f3.2.2-e2.2.2*f3.1)*he2+(e2.1*f3.2.1-e2.2.1*f3.1)*he3
    rcases hdet_f with hd | hd
    · rw [hd,one_mul] at q8;exact ⟨_,q8⟩
    · rw [hd,neg_one_mul] at q8;exact ⟨-D1 dv e2 f3,by linarith⟩
  have hdj:(M:ℤ)∣((j:ℤ)-(j':ℤ)):=by
    have q8:D1 e1 e2 f3*((j:ℤ)-(j':ℤ))=(M:ℤ)*D1 e1 dv f3:=by
     dsimp [D1,dv]
     linear_combination -(e1.2.1*f3.2.2-e1.2.2*f3.2.1)*he1 + (e1.1*f3.2.2-e1.2.2*f3.1)*he2-(e1.1*f3.2.1-e1.2.1*f3.1)*he3
    rcases hdet_f with hd | hd
    · rw [hd,one_mul] at q8;exact ⟨_,q8⟩
    · rw [hd,neg_one_mul] at q8;exact ⟨-D1 e1 dv f3,by linarith⟩
  have v9:i=i':=D2 h1.2.1 h2.2.1 hdi;have v8:j=j':=D2 h1.2.2 h2.2.2 hdj;subst v9;subst v8;have hv1:v.1=v'.1:=mul_left_cancel₀ (by exact_mod_cast q5.ne') (by linarith:(M:ℤ)*v.1=(M:ℤ)*v'.1)
  have hv2:v.2.1=v'.2.1:=mul_left_cancel₀ (by exact_mod_cast q5.ne') (by linarith:(M:ℤ)*v.2.1=(M:ℤ)*v'.2.1);have hv3:v.2.2=v'.2.2:=mul_left_cancel₀ (by exact_mod_cast q5.ne') (by linarith:(M:ℤ)*v.2.2=(M:ℤ)*v'.2.2)
  exact Prod.ext (Prod.ext hv1 (Prod.ext hv2 hv3)) rfl
 have hφ_bd:∀ t∈dom,
    |p3*((φ t).2:E)| <= 4*(M:E)*A /\
    |p2*((φ t).1:E)-p3*((φ t).2:E)| <= 4*(M:E)*B /\
    g12∣(φ t).2/\m2∣a2'*(φ t).1+a3*((φ t).2/g12):=by
  rintro ⟨v,i,j⟩ ht;have hpl:=hφ3_plane (v,i,j) ht;simp only [dom,mpd,mrg] at ht;have hiM:(i:E)<=(M:E):=by exact_mod_cast ht.2.1.le
  have hjM:(j:E)<=(M:E):=by exact_mod_cast ht.2.2.le
  have hNφ:N ((φ3 (v,i,j)).1,(φ3 (v,i,j)).2.1,(φ3 (v,i,j)).2.2)<=4*(M:E):=by
    have heq:(((φ3 (v,i,j)).1:E),((φ3 (v,i,j)).2.1:E),((φ3 (v,i,j)).2.2:E)) = (((M:E)*(v.1:E)+(i:E)*(e1.1:E))+(j:E)*(e2.1:E),((M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E))+(j:E)*(e2.2.1:E),((M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))+(j:E)*(e2.2.2:E)):=by
     refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [φ3] <;> push_cast <;> ring
    rw [heq]
    have h1:=hadd ((M:E)*(v.1:E)+(i:E)*(e1.1:E),(M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E),(M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))
            ((j:E)*(e2.1:E),(j:E)*(e2.2.1:E),(j:E)*(e2.2.2:E))
    have h2:=hadd ((M:E)*(v.1:E),(M:E)*(v.2.1:E),(M:E)*(v.2.2:E))
            ((i:E)*(e1.1:E),(i:E)*(e1.2.1:E),(i:E)*(e1.2.2:E))
    have hsM:=hsmul (M:E) (v.1,v.2.1,v.2.2);have hsi:=hsmul (i:E) (e1.1,e1.2.1,e1.2.2);have hsj:=hsmul (j:E) (e2.1,e2.2.1,e2.2.2);rw [aon hMR.le] at hsM;rw [aon (ncn i)] at hsi;rw [aon (ncn j)] at hsj
    have hnn:∀ u,0<=N u:=fun u=>ltr (div_nonneg (abs_nonneg _) hA.le) (lml _ _);nlinarith [hNS v ht.1,hnn (e1.1,e1.2.1,e1.2.2),hnn (e2.1,e2.2.1,e2.2.2)]
  have v0:a1abs∣a2*(φ3 (v,i,j)).2.1+a3*(φ3 (v,i,j)).2.2:=by
    dsimp [a1abs];rw [abs_dvd];exact ⟨-(φ3 (v,i,j)).1,by linarith⟩
  have q4:g12∣a3*(φ3 (v,i,j)).2.2:=by
    have h1:g12∣a2*(φ3 (v,i,j)).2.1+a3*(φ3 (v,i,j)).2.2 :=dvd_trans q0 v0;have h2:g12∣a2*(φ3 (v,i,j)).2.1 :=dvd_mul_of_dvd_left (Int.gcd_dvd_right a1 a2) _
    have:=dvd_sub h1 h2
    simpa using this
  have w9:g12∣(φ3 (v,i,j)).2.2:=q6.dvd_of_dvd_mul_left q4
  have v6:m2∣a2'*(φ3 (v,i,j)).2.1+a3*((φ3 (v,i,j)).2.2/g12):=by
    obtain ⟨q,hq⟩:=v0;refine ⟨q,?_⟩;have v3:g12*((φ3 (v,i,j)).2.2/g12)=(φ3 (v,i,j)).2.2 :=Int.mul_ediv_cancel' w9
    have v5:g12*(a2'*(φ3 (v,i,j)).2.1+a3*((φ3 (v,i,j)).2.2/g12)) = g12*(m2*q):=by
     calc
      g12*(a2'*(φ3 (v,i,j)).2.1+a3*((φ3 (v,i,j)).2.2/g12))
         = (g12*a2')*(φ3 (v,i,j)).2.1+a3*(g12*((φ3 (v,i,j)).2.2/g12)):=by ring
      _ = a2*(φ3 (v,i,j)).2.1+a3*(φ3 (v,i,j)).2.2:=by rw [q7,v3]
      _ = a1abs*q:=hq
      _ = (g12*m2)*q:=by rw [q3]
      _ = g12*(m2*q):=by ring
    exact mul_left_cancel₀ (ne_of_gt q1) v5
  exact ⟨(div_le_iff₀ hA).mp ((lml _ _).trans hNφ),(div_le_iff₀ hB).mp ((ltr (lml _ _) (lmr _ _)).trans hNφ),w9,v6⟩
 let I3:=(Finset.Icc ⌊-(4*(M:E)*A/p3)⌋ ⌈4*(M:E)*A/p3⌉).filter (fun z3=>g12∣1*z3-0)
 let F2:ℤ->Finset ℤ:=fun z3 =>
  (Finset.Icc ⌊(p3*(z3:E)-4*(M:E)*B)/p2⌋
          ⌈(p3*(z3:E)+4*(M:E)*B)/p2⌉).filter
    (fun z2=>m2∣a2'*z2-(-(a3*(z3/g12))))
 let box:=I3.sigma F2
 have w8:(dom.image φ)⊆box.image (fun p=>(p.2,p.1)):=by
  intro z hz;rcases mim.mp hz with ⟨t,ht,rfl⟩;have hbd:=hφ_bd t ht;refine mim.mpr ⟨⟨(φ t).2,(φ t).1⟩,?_,rfl⟩;rw [Finset.mem_sigma];refine ⟨mf.mpr ⟨mfc.mpr ⟨?_,?_⟩,?_⟩,mf.mpr ⟨mfc.mpr ⟨?_,?_⟩,?_⟩⟩
  ·
    have hle:-(4*(M:E)*A/p3)<=((φ t).2:E):=by
     have:=(abs_le.mp hbd.1).1;rw [← neg_div,div_le_iff₀ hp3];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).2:E)<=4*(M:E)*A/p3:=by
     have:=(abs_le.mp hbd.1).2;rw [le_div_iff₀ hp3];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
  · simpa using hbd.2.2.1
  ·
    have hle:(p3*((φ t).2:E)-4*(M:E)*B)/p2<=((φ t).1:E):=by
     have:=(abs_le.mp hbd.2.1).1;rw [div_le_iff₀ hp2];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).1:E)<=(p3*((φ t).2:E)+4*(M:E)*B)/p2:=by
     have:=(abs_le.mp hbd.2.1).2;rw [le_div_iff₀ hp2];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
  · simpa [sub_neg_eq_add] using hbd.2.2.2
 have u4:(0:E) < (g12:E):=by exact_mod_cast q1
 have u5:(0:E) < (m2:E):=by exact_mod_cast q9
 have v1:(I3.card:E)<=10*(M:E)*A/(p3*(g12:E)):=by
  have hlo:-(4*(M:E)*A/p3)<=4*(M:E)*A/p3:=by
    have:0<=4*(M:E)*A/p3:=by positivity
    linarith
  have h:=Q3 1 0 g12 q1 isCoprime_one_left
    (-(4*(M:E)*A/p3)) (4*(M:E)*A/p3) hlo
  have hd:(4*(M:E)*A/p3 - -(4*(M:E)*A/p3))/(g12:E) = 8*(M:E)*A/(p3*(g12:E)):=by ring
  rw [hd] at h
  have h2:(3:E)<=2*(M:E)*A/(p3*(g12:E)):=by
    rw [le_div_iff₀ (by positivity)];have u1:0 < p3*(g12:E):=by positivity
    have:=(div_le_iff₀ hA).mp hM3
    linarith
  have u0:8*(M:E)*A/(p3*(g12:E))+2*(M:E)*A/(p3*(g12:E)) = 10*(M:E)*A/(p3*(g12:E)):=by ring
  change (((Finset.Icc ⌊-(4*(M:E)*A/p3)⌋ ⌈4*(M:E)*A/p3⌉).filter _).card:E)<=_;linarith
 have v2:∀ z3:ℤ,((F2 z3).card:E)<=10*(M:E)*B/(p2*(m2:E)):=by
  intro z3;have hlo:(p3*(z3:E)-4*(M:E)*B)/p2<=(p3*(z3:E)+4*(M:E)*B)/p2 :=dlr (by linarith [mul_nonneg hMR.le hB.le]) hp2.le;have h:=Q3 a2' (-(a3*(z3/g12))) m2 q9 w4 _ _ hlo
  have hd:((p3*(z3:E)+4*(M:E)*B)/p2-(p3*(z3:E)-4*(M:E)*B)/p2)/(m2:E) = 8*(M:E)*B/(p2*(m2:E)):=by ring
  rw [hd] at h
  have h2:(3:E)<=2*(M:E)*B/(p2*(m2:E)):=by
    rw [le_div_iff₀ (by positivity)];have u1:0 < p2*(m2:E):=by positivity
    have:=(div_le_iff₀ hB).mp hM2
    linarith
  have u0:8*(M:E)*B/(p2*(m2:E))+2*(M:E)*B/(p2*(m2:E)) = 10*(M:E)*B/(p2*(m2:E)):=by ring
  change (((Finset.Icc ⌊(p3*(z3:E)-4*(M:E)*B)/p2⌋
          ⌈(p3*(z3:E)+4*(M:E)*B)/p2⌉).filter _).card:E)<=_
  linarith
 have w7:(g12:E)*(m2:E) = |(a1:E)|:=by
  have:(g12:E)*(m2:E)=(a1abs:E):=by exact_mod_cast q3
  rw [this];dsimp [a1abs];exact Int.cast_abs
 have w6:(box.card:E)<=100*(M:E)^2*A*B/(p2*p3 * |(a1:E)|):=by
  rw [Finset.card_sigma,Nat.cast_sum]
  calc
    (∑ z3∈I3,((F2 z3).card:E))
      <= ∑ _z3∈I3,(10*(M:E)*B/(p2*(m2:E))) :=
     sls (fun z3 _=>v2 z3)
    _ = (I3.card:E)*(10*(M:E)*B/(p2*(m2:E))):=by simp
    _ <= (10*(M:E)*A/(p3*(g12:E)))*(10*(M:E)*B/(p2*(m2:E))) :=mlr v1 (by positivity)
    _ = 100*(M:E)^2*A*B/(p2*p3*((g12:E)*(m2:E))):=by ring
    _ = 100*(M:E)^2*A*B/(p2*p3 * |(a1:E)|):=by rw [w7]
 have w5:(dom.card:E)=(S.card:E)*(M:E)^2:=by
  simp only [dom,card_product,card_range];push_cast;ring
 have hle:(S.card:E)*(M:E)^2 <= (100*A*B/(p2*p3 * |(a1:E)|))*(M:E)^2:=by
  calc
    (S.card:E)*(M:E)^2=(dom.card:E):=w5.symm
    _ = ((dom.image φ).card:E):=by exact_mod_cast (Finset.card_image_iff.mpr hφ_inj).symm
    _ <= ((box.image (fun p=>(p.2,p.1))).card:E) := by exact_mod_cast clc w8
    _ <= (box.card:E):=by exact_mod_cast card_image_le
    _ <= 100*(M:E)^2*A*B/(p2*p3 * |(a1:E)|):=w6
    _ = (100*A*B/(p2*p3 * |(a1:E)|))*(M:E)^2:=by ring
 exact le_of_mul_le_mul_right hle (pow_pos hMR 2)
lemma Q4 {a b:ℤ} (h:a∣b):a∣|b|:=by
 rcases le_or_gt 0 b with hb | hb
 · rwa [aon hb]
 · rw [abs_of_neg hb];exact h.neg_right
lemma R4 {A B θ:E} (hA:0<=A) (hB:0<=B) (hθ0:0<=θ) (hθ1:θ<=1) :
  min A B<=A^θ*B^(1-θ):=by
 by_cases hA0:A=0
 ·
  subst hA0;have q0:min 0 B<=0:=min_le_left 0 B;exact q0.trans (by positivity)
 ·
  by_cases hB0:B=0
  ·
   subst hB0;have q0:min A 0<=0:=min_le_right A 0;exact q0.trans (by positivity)
  ·
   have hAp:0 < A:=lt_of_le_of_ne hA (Ne.symm hA0);have hBp:0 < B:=lt_of_le_of_ne hB (Ne.symm hB0);rcases le_total A B with hAB | hBA
   ·
    rw [min_eq_left hAB];have h1:A^(1-θ)<=B^(1-θ):=rpl hA hAB (by linarith)
    calc
     A=A^(θ+(1-θ)):=by simp
     _ = A^θ*A^(1-θ):=rpa hAp θ (1-θ)
     _ <= A^θ*B^(1-θ):=mll h1 (rpow_nonneg hA θ)
   ·
    rw [min_eq_right hBA];have h1:B^θ<=A^θ:=rpl hB hBA hθ0
    calc
     B=B^(θ+(1-θ)):=by simp
     _ = B^θ*B^(1-θ):=rpa hBp θ (1-θ)
     _ <= A^θ*B^(1-θ):=mlr h1 (rpow_nonneg hB (1-θ))
lemma M1 (T:ℕ) {U V:E} (hU:0<=U) (hV:0<=V) :
  ∑ t∈rg T,min ((2:E)^t*U) (V/(2:E)^t) <= 4*(U*V)^(1/2:E):=by
 classical
 by_cases hUV:U*V=0
 ·
  rcases mul_eq_zero.mp hUV with rfl | rfl
  ·
   have h0:∀ t∈rg T,min ((2:E)^t*0) (V/(2:E)^t)=0:=by
    intro t _;rw [mul_zero];exact min_eq_left (by positivity)
   rw [Finset.sum_eq_zero h0];positivity
  ·
   have h0:∀ t∈rg T,min ((2:E)^t*U) (0/(2:E)^t)=0:=by
    intro t _;rw [zero_div];exact min_eq_right (by positivity)
   rw [Finset.sum_eq_zero h0];positivity
 ·
  have q4:0 < U:=lt_of_le_of_ne hU (fun h=>hUV (by rw [← h,zero_mul]));have q3:0 < V:=lt_of_le_of_ne hV (fun h=>hUV (by rw [← h,mul_zero]));let M:E:=(U*V)^(1/2:E);have w5:M*M=U*V:=by dsimp [M];rw [← rpa (by positivity)];norm_num
  let Slo:=(rg T).filter (fun t=>(2:E)^t*U<=M);let Shi:=(rg T).filter (fun t=>¬ ((2:E)^t*U<=M));rw [← Finset.sum_filter_add_sum_filter_not (rg T) (fun t=>(2:E)^t*U<=M)]
  have hlo:∑ t∈Slo,min ((2:E)^t*U) (V/(2:E)^t)<=2*M:=by
   by_cases hne:Slo.Nonempty
   ·
    let tm:=Slo.max' hne;have q1:tm∈Slo:=Finset.max'_mem Slo hne;have q7:(2:E)^tm*U<=M:=(mf.mp q1).2
    have hsub:Slo⊆rg (tm+1):=fun t ht =>
     mrg.mpr (Nat.lt_succ_of_le (le_max' Slo t ht))
    have q6:∑ t∈rg (tm+1),(2:E)^t=(2:E)^(tm+1)-1:=by
     induction tm with
     | zero=>norm_num
     | succ n ih=>rw [sum_range_succ,ih,pow_succ];ring
    calc
     ∑ t∈Slo,min ((2:E)^t*U) (V/(2:E)^t)
       <= ∑ t∈Slo,((2:E)^t*U):=sls (fun t _=>min_le_left _ _)
     _ <= ∑ t∈rg (tm+1),((2:E)^t*U) :=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
     _ = (∑ t∈rg (tm+1),(2:E)^t)*U:=(sum_mul _ _ _).symm
     _ = ((2:E)^(tm+1)-1)*U:=by rw [q6]
     _ <= 2*((2:E)^tm*U):=by rw [pow_succ];nlinarith
     _ <= 2*M:=by linarith
   · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty];positivity
  have hhi:∑ t∈Shi,min ((2:E)^t*U) (V/(2:E)^t)<=2*M:=by
   by_cases hne:Shi.Nonempty
   ·
    let t0:=Shi.min' hne;have q2:t0∈Shi:=Finset.min'_mem Shi hne;have q8:M < (2:E)^t0*U:=lt_of_not_ge (mf.mp q2).2
    have w4:V/(2:E)^t0<=M:=by
     rw [div_le_iff₀ (by positivity)]
     have:M*M < (2:E)^t0*U*M:=by nlinarith [rpow_pos_of_pos (mul_pos q4 q3) (1/2:E)]
     nlinarith
    have q0:∀ n:ℕ,∑ k∈rg n,((1/2:E)^k)<=2:=by
     intro n
     have h:∑ k∈rg n,((1/2:E)^k)=2-2*(1/2:E)^n:=by
      induction n with
      | zero=>norm_num
      | succ k ih=>rw [sum_range_succ,ih,pow_succ];ring
     rw [h];linarith [pow_nonneg (by norm_num:(0:E)<=1/2) n]
    have w1:∑ t∈Shi,(V/(2:E)^t) <= (V/(2:E)^t0)*∑ k∈rg T,((1/2:E)^k):=by
     let shift:ℕ->ℕ:=fun t=>t-t0
     have w0:Set.InjOn shift Shi:=by
      intro a ha b hb heq;have w3:t0<=a:=min'_le Shi a ha;have w2:t0<=b:=min'_le Shi b hb;dsimp [shift] at heq;omega
     have hsub:Shi.image shift⊆rg T:=by
      intro k hk;rcases mim.mp hk with ⟨t,ht,rfl⟩;have htT:t < T:=mrg.mp (mf.mp ht).1;exact mrg.mpr (by dsimp [shift];omega)
     calc
      ∑ t∈Shi,(V/(2:E)^t)
        = ∑ t∈Shi,((V/(2:E)^t0)*(1/2:E)^(t-t0)):=by
       apply sum_congr rfl;intro t ht;have q5:t0<=t:=min'_le Shi t ht;have q9:(2:E)^t=(2:E)^t0*(2:E)^(t-t0):=by rw [← pow_add,Nat.add_sub_cancel' q5]
       rw [q9,one_div,inv_pow];field_simp [pow_ne_zero t0 (by norm_num:(2:E)≠0),pow_ne_zero (t-t0) (by norm_num:(2:E)≠0)]
      _ = (V/(2:E)^t0)*∑ t∈Shi,((1/2:E)^(shift t)):=by rw [← mul_sum]
      _ = (V/(2:E)^t0)*∑ k∈Shi.image shift,((1/2:E)^k):=by rw [Finset.sum_image (fun a ha b hb h=>w0 ha hb h)]
      _ <= (V/(2:E)^t0)*∑ k∈rg T,((1/2:E)^k) := mll
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)) (by positivity)
    calc
     ∑ t∈Shi,min ((2:E)^t*U) (V/(2:E)^t)
       <= ∑ t∈Shi,(V/(2:E)^t):=sls (fun t _=>min_le_right _ _)
     _ <= (V/(2:E)^t0)*∑ k∈rg T,((1/2:E)^k):=w1
     _ <= (V/(2:E)^t0)*2:=mll (q0 T) (by positivity)
     _ <= 2*M:=by linarith
   · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty];positivity
  linarith
lemma P0 (T:ℕ) {α:E} (hα:0 < α) :
  ∑ t∈rg T,((2:E)^t)^(-α)<=1/(1-(2:E)^(-α)):=by
 let r:E:=(2:E)^(-α);have q1:0 < r:=rpow_pos_of_pos (by norm_num) _
 have q4:r < 1:=by
  dsimp [r];rw [rpow_neg (by norm_num)];exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
 have q0:0 < 1-r:=by linarith
 have q2:∀ t:ℕ,((2:E)^t)^(-α)=r^t:=by
  intro t;dsimp [r];rw [← rpn (2:E) t,← rpm (by norm_num),← rpn ((2:E)^(-α)) t,← rpm (by norm_num)];congr 1;ring
 have q3:∑ t∈rg T,r^t=(1-r^T)/(1-r):=by
  induction T with
  | zero=>simp
  | succ n ih =>
   rw [sum_range_succ,ih,pow_succ];field_simp [q0.ne'];ring
 calc
  ∑ t∈rg T,((2:E)^t)^(-α)=∑ t∈rg T,r^t :=sum_congr rfl (fun t _=>q2 t)
  _ = (1-r^T)/(1-r):=q3
  _ <= 1/(1-r):=dlr (by linarith [pow_nonneg q1.le T]) q0.le
lemma B7 {S:Finset ℕ} {X α:E} (hX:0 < X) (hα:0 < α)
  (hS:∀ t∈S,(2:E)^t<=X) :
  ∑ t∈S,((2:E)^t)^α<=(1/(1-(2:E)^(-α)))*X^α:=by
 by_cases hne:S.Nonempty
 ·
  let tm:=S.max' hne;have q1:(2:E)^tm<=X:=hS tm (Finset.max'_mem S hne)
  have hsub:S⊆rg (tm+1):=fun t ht =>
   mrg.mpr (Nat.lt_succ_of_le (le_max' S t ht))
  have h1:∑ t∈S,((2:E)^t)^α<=∑ t∈rg (tm+1),((2:E)^t)^α :=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
  have q4:∑ t∈rg (tm+1),((2:E)^t)^α = ((2:E)^tm)^α*∑ k∈rg (tm+1),((2:E)^k)^(-α):=by
   rw [mul_sum];rw [← Finset.sum_range_reflect (fun t=>((2:E)^t)^α) (tm+1)];apply sum_congr rfl;intro k hk;have q2:k<=tm:=by have:=mrg.mp hk;omega
   have q7:tm+1-1-k=tm-k:=by omega
   rw [q7]
   have q6:(2:E)^(tm-k)=(2:E)^tm*((2:E)^k)⁻¹:=by
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero k (by norm_num:(2:E)≠0)),← pow_add,Nat.sub_add_cancel q2]
   rw [q6,mul_rpow (by positivity) (by positivity),Real.inv_rpow (by positivity),← rpow_neg (by positivity)]
  have q3:=P0 (tm+1) hα;have q0:((2:E)^tm)^α<=X^α:=rpl (by positivity) q1 hα.le
  calc
   ∑ t∈S,((2:E)^t)^α<=((2:E)^tm)^α*∑ k∈rg (tm+1),((2:E)^k)^(-α) :=q4 ▸ h1
   _ <= X^α*(1/(1-(2:E)^(-α))) :=mul_le_mul q0 q3 (by positivity) (by positivity)
   _ = (1/(1-(2:E)^(-α)))*X^α:=mul_comm _ _
 ·
  rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
  have q5:(2:E)^(-α) < 1:=by
   rw [rpow_neg (by norm_num)];exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
  have:0 < 1-(2:E)^(-α):=by linarith
  positivity
lemma R6 {ι:Type*} (S:Finset ι) (f:ι->E) {α0 R s:E}
  (hR:0<=R) (hs:0 < s)
  (hbd:∀ x∈S,|f x-α0| <= R)
  (hsep:∀ x∈S,∀ y∈S,x≠y->s <= |f x-f y|) :
  (S.card:E)<=1+2*R/s:=by
 classical
 by_cases hcard:S.card<=1
 ·
  have:(S.card:E)<=1:=by exact_mod_cast hcard
  linarith [show 0<=2*R/s by positivity]
 ·
  have q2:Set.InjOn f S:=by
   intro x hx y hy heq
   by_contra hne
   have:=hsep x hx y hy hne
   rw [heq,sub_self,abs_zero] at this;linarith
  let img:=S.image f;have q0:img.card=S.card:=Finset.card_image_iff.mpr q2;let t:=img.card;let emb:=img.orderEmbOfFin rfl
  have q4:∀ i:ℕ,(hi:i+1 < t)->s<=emb ⟨i+1,hi⟩-emb ⟨i,by omega⟩:=by
   intro i hi;rcases mim.mp (oem img rfl ⟨i,by omega⟩) with ⟨x,hx,hfx⟩;rcases mim.mp (oem img rfl ⟨i+1,hi⟩) with ⟨y,hy,hfy⟩
   have hlt:emb ⟨i,by omega⟩ < emb ⟨i+1,hi⟩:=emb.strictMono (by show i < i+1;omega);have hne:x≠y:=fun h=>by subst h;linarith
   have q1:=hsep y hy x hx hne.symm;rw [hfx,hfy,aop (sub_pos.mpr hlt)] at q1;exact q1
  let term:ℕ->E:=fun i =>
   if hi:i+1 < t then emb ⟨i+1,hi⟩-emb ⟨i,by omega⟩ else 0
  have q3:∀ k:ℕ,(hk:k<=t-1) -> ∑ i∈rg k,term i=emb ⟨k,by omega⟩-emb ⟨0,by omega⟩:=by
   intro k hk;induction k with
   | zero=>simp
   | succ k ih =>
    rw [sum_range_succ,ih (by omega)];have hlt:k+1 < t:=by omega
    simp only [term,hlt,↓reduceDIte];ring
  have q5:emb ⟨t-1,by omega⟩-emb ⟨0,by omega⟩<=2*R:=by
   rcases mim.mp (oem img rfl ⟨0,by omega⟩) with ⟨x0,hx0,hfx0⟩;rcases mim.mp (oem img rfl ⟨t-1,by omega⟩) with ⟨x1,hx1,hfx1⟩;have h0:=abs_le.mp (hbd x0 hx0);have h1:=abs_le.mp (hbd x1 hx1)
   linarith
  have q6:((t-1:ℕ):E)*s<=2*R:=by
   calc
    ((t-1:ℕ):E)*s=∑ _i∈rg (t-1),s:=by simp
    _ <= ∑ i∈rg (t-1),term i:=by
     apply sls;intro i hi;have hlt:i+1 < t:=by have:=mrg.mp hi;omega
     simp only [term,hlt,↓reduceDIte];exact q4 i hlt
    _ = emb ⟨t-1,by omega⟩-emb ⟨0,by omega⟩:=q3 (t-1) le_rfl
    _ <= 2*R:=q5
  have ht1:((t-1:ℕ):E)<=2*R/s:=(le_div_iff₀ hs).mpr q6
  have q7:(S.card:E)=((t-1:ℕ):E)+1:=by
   rw [← q0];change (t:E)=((t-1:ℕ):E)+1;rw [Nat.cast_sub (by omega:1<=t),Nat.cast_one];ring
  linarith
lemma R8 {P p1 p2:ℕ} {a1 A:ℤ}
  (_hP:2<=P) (hp1_ico:p1∈Finset.Ico P (2*P)) (hp1:Nat.Prime p1)
  (hp2:Nat.Prime p2) (h12:p1≠p2) (ha1_ne:a1≠0) (ha1_lt:|a1| < (P:ℤ)^2) :
  ((Finset.Ico P (2*P)).filter (fun p3 =>
   Nat.Prime p3/\p3≠p1/\((p1:ℤ)^2∣a1*(p2:ℤ)^2*(p3:ℤ)^2-A))).card<=2:=by
 let F:=(Finset.Ico P (2*P)).filter (fun p3 =>
  Nat.Prime p3/\p3≠p1/\((p1:ℤ)^2∣a1*(p2:ℤ)^2*(p3:ℤ)^2-A))
 change F.card<=2
 by_contra hgt
 have v2:3<=F.card:=by omega
 let emb:=F.orderEmbOfFin rfl;let x:=emb ⟨0,by omega⟩;let y:=emb ⟨1,by omega⟩;let z:=emb ⟨2,by omega⟩;have q6:x∈F:=oem F rfl _;have q5:y∈F:=oem F rfl _;have q4:z∈F:=oem F rfl _
 have hxy:x < y:=emb.strictMono (show (⟨0,by omega⟩:Fin F.card) < ⟨1,by omega⟩ by show 0 < 1;omega);have hyz:y < z:=emb.strictMono (show (⟨1,by omega⟩:Fin F.card) < ⟨2,by omega⟩ by show 1 < 2;omega);have w4:P<=p1:=(mfo.mp hp1_ico).1
 have q2:¬ ((p1:ℤ)^2∣a1):=by
  intro hdvd;have hle:(p1:ℤ)^2 <= |a1|:=Int.le_of_dvd (abs_pos.mpr ha1_ne) (Q4 hdvd);have v1:(P:ℤ)^2<=(p1:ℤ)^2:=by nlinarith
  linarith
 have q3:∀ u v:ℕ,u∈F->v∈F->u < v->(p1:ℤ)∣(u:ℤ)+(v:ℤ):=by
  intro u v hu hv huv;have q9:=mf.mp hu;have q8:=mf.mp hv
  have hsub:(p1:ℤ)^2∣a1*(p2:ℤ)^2*((v:ℤ)^2-(u:ℤ)^2):=by
   have h1:=q8.2.2.2;have h2:=q9.2.2.2;have w1:a1*(p2:ℤ)^2*((v:ℤ)^2-(u:ℤ)^2) = (a1*(p2:ℤ)^2*(v:ℤ)^2-A)-(a1*(p2:ℤ)^2*(u:ℤ)^2-A):=by ring
   rw [w1];exact dvd_sub h1 h2
  have q7:IsCoprime ((p1:ℤ)^2) ((p2:ℤ)^2):=by
   have w2:Nat.Coprime p1 p2:=(Nat.coprime_primes hp1 hp2).mpr h12;exact ((Nat.isCoprime_iff_coprime.mpr w2).pow_left).pow_right
  have w0:(p1:ℤ)^2∣a1*((v:ℤ)^2-(u:ℤ)^2):=by
   have w3:a1*(p2:ℤ)^2*((v:ℤ)^2-(u:ℤ)^2) = (p2:ℤ)^2*(a1*((v:ℤ)^2-(u:ℤ)^2)):=by ring
   rw [w3] at hsub;exact q7.dvd_of_dvd_mul_left hsub
  have q1:Prime (p1:ℤ):=Nat.prime_iff_prime_int.mp hp1
  have q0:(p1:ℤ)∣(v:ℤ)^2-(u:ℤ)^2:=by
   by_cases hpa:(p1:ℤ)∣a1
   ·
    rcases hpa with ⟨a1',ha1'⟩
    have hnot_p1_a1':¬ ((p1:ℤ)∣a1'):=by
     intro h;rcases h with ⟨k,rfl⟩;exact q2 ⟨k,by rw [ha1'];ring⟩
    have hd2:(p1:ℤ)∣a1'*((v:ℤ)^2-(u:ℤ)^2):=by
     rcases w0 with ⟨k,hk⟩;refine ⟨k,?_⟩;have w5:(p1:ℤ)*(a1'*((v:ℤ)^2-(u:ℤ)^2))=(p1:ℤ)*((p1:ℤ)*k):=by rw [ha1'] at hk;linarith
     exact mul_left_cancel₀ (by exact_mod_cast hp1.ne_zero) w5
    exact (q1.dvd_or_dvd hd2).resolve_left hnot_p1_a1'
   ·
    have h1:(p1:ℤ)∣a1*((v:ℤ)^2-(u:ℤ)^2) :=(dvd_pow_self (p1:ℤ) (by norm_num:2≠0)).trans w0;exact (q1.dvd_or_dvd h1).resolve_left hpa
  have w6:(v:ℤ)^2-(u:ℤ)^2=((v:ℤ)-(u:ℤ))*((u:ℤ)+(v:ℤ)):=by ring
  rw [w6] at q0;rcases q1.dvd_or_dvd q0 with hsub_d | hadd_d
  ·
   exfalso
   have hle:(p1:ℤ)<=(v:ℤ)-(u:ℤ):=Int.le_of_dvd (by omega) hsub_d;have v0:P<=u:=(mfo.mp q9.1).1;have w9:v < 2*P:=(mfo.mp q8.1).2;omega
  · exact hadd_d
 have h1:(p1:ℤ)∣(x:ℤ)+(y:ℤ):=q3 x y q6 q5 hxy;have h2:(p1:ℤ)∣(x:ℤ)+(z:ℤ):=q3 x z q6 q4 (hxy.trans hyz)
 have h3:(p1:ℤ)∣(z:ℤ)-(y:ℤ):=by
  have:(z:ℤ)-(y:ℤ)=((x:ℤ)+(z:ℤ))-((x:ℤ)+(y:ℤ)):=by ring
  rw [this];exact dvd_sub h2 h1
 have hle:(p1:ℤ)<=(z:ℤ)-(y:ℤ):=Int.le_of_dvd (by omega) h3;have w8:P<=y:=(mfo.mp (mf.mp q5).1).1;have w7:z < 2*P:=(mfo.mp (mf.mp q4).1).2;omega
def D8 (P p n:ℕ):Prop := p∈Finset.Ico P (2*P)/\Nat.Prime p/\p^2∣n /\ ∀ q∈Finset.Ico P (2*P),Nat.Prime q->q^2∣n->p<=q
lemma G2 {P p p' n:ℕ} (h1:D8 P p n) (h2:D8 P p' n) :
  p=p' :=
 le_antisymm (h1.2.2.2 p' h2.1 h2.2.1 h2.2.2.1) (h2.2.2.2 p h1.1 h1.2.1 h1.2.2.1)
lemma K6 {P p r d:ℕ} (h:D8 P p (p^2*(d*r))) :
  D8 P p (p^2*r):=by
 refine ⟨h.1,h.2.1,dvd_mul_right _ _,?_⟩;intro q hq_ico hq_pr hq_dvd;apply h.2.2.2 q hq_ico hq_pr;have q0:p^2*r∣p^2*(d*r):=⟨d,by ring⟩;exact hq_dvd.trans q0
def T6 (P:ℕ):Finset (ℕ × ℕ × ℕ) := ((Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P))).filter (fun t =>
  Nat.Prime t.1/\Nat.Prime t.2.1/\Nat.Prime t.2.2 /\
  t.1≠t.2.1/\t.1≠t.2.2/\t.2.1≠t.2.2)
lemma L6 (P:ℕ):((T6 P).card:E)<=(P:E)^3:=by
 have h1:(T6 P).card <= ((Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P))).card :=card_filter_le _ _;simp only [card_product,Nat.card_Ico] at h1;have h2:2*P-P=P:=by omega
 rw [h2] at h1;have q0:((T6 P).card:E)<=(P:E)*((P:E)*(P:E)):=by exact_mod_cast h1
 linarith
noncomputable def T2 (N H P D D':ℕ) (t:ℕ × ℕ × ℕ):Finset (ℕ × ℕ × ℕ):=by
 classical
 let Qmax:=2*N/P^2
 exact ((Finset.Icc 1 Qmax)×ˢ(Finset.Icc 1 Qmax)×ˢ(Finset.Icc 1 Qmax)).filter (fun q =>
  t.1^2*q.1<=2*N/\t.2.1^2*q.2.1<=2*N/\t.2.2^2*q.2.2<=2*N /\
  |((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| < (H:ℤ) /\
  |((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| < (H:ℤ) /\
  |((t.1:ℤ)^2*(q.1:ℤ)-(t.2.1:ℤ)^2*(q.2.1:ℤ))| < (H:ℤ) /\
  D8 P t.1 (t.1^2*q.1) /\
  D8 P t.2.1 (t.2.1^2*q.2.1) /\
  D8 P t.2.2 (t.2.2^2*q.2.2) /\
  Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2<=D /\
  Nat.gcd q.1 q.2.1<=D')
noncomputable def D0 (N H P D D':ℕ):ℕ :=∑ t∈T6 P,(T2 N H P D D' t).card
def T4 (q:ℕ × ℕ × ℕ):ℤ × ℤ × ℤ:=((q.1:ℤ),(q.2.1:ℤ),(q.2.2:ℤ))
lemma G5:Function.Injective T4:=by
 intro a b h;simp only [T4,Prod.mk.injEq,Nat.cast_inj] at h;rcases a with ⟨a1,a2,a3⟩;rcases b with ⟨b1,b2,b3⟩;simp only [Prod.mk.injEq] at h ⊢;exact h
def Q1 (Q:Finset (ℕ × ℕ × ℕ)):Prop :=∃ w1∈Q,∃ w2∈Q,∃ w3∈Q,D1 (T4 w1) (T4 w2) (T4 w3)≠0
def R7 (Q:Finset (ℕ × ℕ × ℕ)):Prop := ¬ Q1 Q /\ ∃ w1∈Q,∃ w2∈Q,
  let u:=T4 w1;let v:=T4 w2
  u.2.1*v.2.2-u.2.2*v.2.1≠0 \/
  u.2.2*v.1-u.1*v.2.2≠0 \/
  u.1*v.2.1-u.2.1*v.1≠0
def M0 (Q:Finset (ℕ × ℕ × ℕ)):Prop :=Q.Nonempty/\¬ Q1 Q/\¬ R7 Q
section
open Classical
lemma H8 {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:1<=P) :
  (∑ t∈(T6 P).filter (fun t=>Q1 (T2 N H P D D' t)),((T2 N H P D D' t).card:E)) <= 6000*(N:E)*(H:E)^2/(P:E)^3:=by
 have q0:(0:E) < (P:E):=by exact_mod_cast hP
 have q9:∀ t∈(T6 P).filter (fun t=>Q1 (T2 N H P D D' t)),((T2 N H P D D' t).card:E)<=6000*(N:E)*(H:E)^2/(P:E)^6:=by
  intro t ht;rcases mf.mp ht with ⟨ht_pr,w1,hw1,w2,hw2,w3,hw3,hdet⟩;have q7:=mf.mp ht_pr;have q2:=mpd.mp q7.1;have q1:=mpd.mp q2.2;have q6:P<=t.1:=(mfo.mp q2.1).1
  have q5:P<=t.2.1:=(mfo.mp q1.1).1;have q4:P<=t.2.2:=(mfo.mp q1.2).1;let Q:=T2 N H P D D' t;let S:Finset (ℤ × ℤ × ℤ):=Q.image T4
  have q3:(Q.card:E)=(S.card:E):=by exact_mod_cast (cii Q G5).symm
  have q8:∀ v∈S,
     |((t.2.2:E)^2)*(v.2.2:E)| <= 2*(N:E) /\
     |((t.2.1:E)^2)*(v.2.1:E)-((t.2.2:E)^2)*(v.2.2:E)| <= (H:E) /\
     |((t.1:E)^2)*(v.1:E)-((t.2.2:E)^2)*(v.2.2:E)| <= (H:E):=by
   intro v hv;rcases mim.mp hv with ⟨q,hq,rfl⟩;have hfl:=(mf.mp hq).2;refine ⟨?_,?_,?_⟩
   ·
     dsimp [T4];rw [aon (by positivity)];exact_mod_cast hfl.2.2.1
   ·
     dsimp [T4];have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| <= (H:ℤ):=hfl.2.2.2.2.1.le;exact_mod_cast h
   ·
     dsimp [T4];have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| <= (H:ℤ):=hfl.2.2.2.1.le;exact_mod_cast h
  have h3:=B8 (p1:=(t.1:E)^2) (p2:=(t.2.1:E)^2) (p3:=(t.2.2:E)^2)
   (A:=2*(N:E)) (B:=(H:E))
   (pow_pos (by exact_mod_cast (show 0 < t.1 by omega)) 2)
   (pow_pos (by exact_mod_cast (show 0 < t.2.1 by omega)) 2)
   (pow_pos (by exact_mod_cast (show 0 < t.2.2 by omega)) 2)
   (by positivity) (by positivity) S q8
   ⟨T4 w1,Finset.mem_image_of_mem _ hw1,T4 w2,Finset.mem_image_of_mem _ hw2,T4 w3,Finset.mem_image_of_mem _ hw3,hdet⟩
  rw [q3]
  have w0:(P:E)^6<=(t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2:=by
   have h1:(P:E)^2<=(t.1:E)^2:=pow_le_pow_left₀ q0.le (by exact_mod_cast q6) 2;have h2:(P:E)^2<=(t.2.1:E)^2:=pow_le_pow_left₀ q0.le (by exact_mod_cast q5) 2;have h3':(P:E)^2<=(t.2.2:E)^2:=pow_le_pow_left₀ q0.le (by exact_mod_cast q4) 2
   have h12:(P:E)^4<=(t.1:E)^2*(t.2.1:E)^2:=by
     calc
      (P:E)^4=(P:E)^2*(P:E)^2:=by ring
      _ <= (t.1:E)^2*(t.2.1:E)^2:=mul_le_mul h1 h2 (by positivity) (by positivity)
   calc
     (P:E)^6=(P:E)^4*(P:E)^2:=by ring
     _ <= (t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2:=mul_le_mul h12 h3' (by positivity) (by positivity)
  calc
   (S.card:E)<=3000*(2*(N:E))*(H:E)^2/((t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2):=h3
   _ = 6000*(N:E)*(H:E)^2/((t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2):=by ring
   _ <= 6000*(N:E)*(H:E)^2/(P:E)^6 :=dll (by positivity) (pow_pos q0 6) w0
 calc
  _ <= ∑ _t∈(T6 P).filter (fun t=>Q1 (T2 N H P D D' t)),(6000*(N:E)*(H:E)^2/(P:E)^6):=sls q9
  _ = (((T6 P).filter (fun t=>Q1 (T2 N H P D D' t))).card:E) * (6000*(N:E)*(H:E)^2/(P:E)^6):=by simp
  _ <= (P:E)^3*(6000*(N:E)*(H:E)^2/(P:E)^6):=by
   have h1:(((T6 P).filter (fun t=>Q1 (T2 N H P D D' t))).card:E) <= ((T6 P).card:E):=by exact_mod_cast card_filter_le _ _
   exact mlr (h1.trans (L6 P)) (by positivity)
  _ = 6000*(N:E)*(H:E)^2/(P:E)^3:=by field_simp [q0.ne']
set_option maxHeartbeats 800000 in
lemma G9 {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:1<=P)
  {t:ℕ × ℕ × ℕ} (ht:t∈T6 P)
  (hrk2:R7 (T2 N H P D D' t)) :
  ∃ a1 a2 a3:ℤ,Int.gcd (Int.gcd a1 a2:ℤ) a3=1 /\ (∀ q∈T2 N H P D D' t,a1*(q.1:ℤ)+a2*(q.2.1:ℤ)+a3*(q.2.2:ℤ)=0) /\ ((T2 N H P D D' t).card:E) <= 200*(N:E)*(H:E)/((P:E)^4*max |(a1:E)| (max |(a2:E)| |(a3:E)|)) /\ (let A:ℤ:=a1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a2*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a3*(t.1:ℤ)^2*(t.2.1:ℤ)^2
    A≠0->((T2 N H P D D' t).card:E)<=3200*(H:E)^2 / |(A:E)|):=by
 let Q:=T2 N H P D D' t;rcases hrk2 with ⟨hno3,w1,hw1,w2,hw2,hcross⟩;let u:=T4 w1;let v:=T4 w2;let c1:ℤ:=u.2.1*v.2.2-u.2.2*v.2.1;let c2:ℤ:=u.2.2*v.1-u.1*v.2.2;let c3:ℤ:=u.1*v.2.1-u.2.1*v.1;have u3:c1≠0\/c2≠0\/c3≠0:=hcross
 let g12:ℕ:=Int.gcd c1 c2;let gN:ℕ:=Int.gcd (g12:ℤ) c3;let g:ℤ:=(gN:ℤ)
 have v0:0 < g:=by
  have:gN≠0:=by
   intro h0;have h3:c3=0:=(Int.gcd_eq_zero_iff.mp h0).2;have h12:(g12:ℤ)=0:=(Int.gcd_eq_zero_iff.mp h0).1;have u0:g12=0:=by omega
   have h1:=(Int.gcd_eq_zero_iff.mp u0).1;have h2:=(Int.gcd_eq_zero_iff.mp u0).2;rcases u3 with h | h | h <;> contradiction
  dsimp [g];exact_mod_cast Nat.pos_of_ne_zero this
 have u7:g∣c1:=(Int.gcd_dvd_left (g12:ℤ) c3).trans (Int.gcd_dvd_left c1 c2);have u6:g∣c2:=(Int.gcd_dvd_left (g12:ℤ) c3).trans (Int.gcd_dvd_right c1 c2);have u5:g∣c3:=Int.gcd_dvd_right (g12:ℤ) c3;let a1:ℤ:=c1/g;let a2:ℤ:=c2/g;let a3:ℤ:=c3/g
 have q3:g*a1=c1:=Int.mul_ediv_cancel' u7;have q2:g*a2=c2:=Int.mul_ediv_cancel' u6;have q1:g*a3=c3:=Int.mul_ediv_cancel' u5
 have v3:Int.gcd (Int.gcd a1 a2:ℤ) a3=1:=by
  set d:=Int.gcd (Int.gcd a1 a2:ℤ) a3
  have e3:0 < d:=by
   apply Nat.pos_of_ne_zero;intro h0;have h3:a3=0:=(Int.gcd_eq_zero_iff.mp h0).2;have e8:(Int.gcd a1 a2:ℤ)=0:=(Int.gcd_eq_zero_iff.mp h0).1;have o8:Int.gcd a1 a2=0:=by exact_mod_cast e8
   have h1:a1=0:=(Int.gcd_eq_zero_iff.mp o8).1;have h2:a2=0:=(Int.gcd_eq_zero_iff.mp o8).2;rw [h1,mul_zero] at q3;rw [h2,mul_zero] at q2;rw [h3,mul_zero] at q1;rcases u3 with h | h | h <;> exact h (by omega)
  have v7:(d:ℤ)∣a1:=(Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left a1 a2);have v6:(d:ℤ)∣a2:=(Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right a1 a2);have v5:(d:ℤ)∣a3:=Int.gcd_dvd_right _ _
  have w8:((gN*d:ℕ):ℤ)∣c1:=by push_cast;exact q3 ▸ mul_dvd_mul_left g v7
  have w7:((gN*d:ℕ):ℤ)∣c2:=by push_cast;exact q2 ▸ mul_dvd_mul_left g v6
  have w6:((gN*d:ℕ):ℤ)∣c3:=by push_cast;exact q1 ▸ mul_dvd_mul_left g v5
  have w4:((gN*d:ℕ):ℤ)∣(g12:ℤ):=Int.ofNat_dvd.mpr (Int.dvd_gcd w8 w7);have w5:gN*d∣gN:=Int.dvd_gcd w4 w6;have hle:gN*d<=gN:=Nat.le_of_dvd (by dsimp [g] at v0;omega) w5
  have o9:0 < gN:=by dsimp [g] at v0;omega
  nlinarith
 have q9:∀ q∈Q,a1*(q.1:ℤ)+a2*(q.2.1:ℤ)+a3*(q.2.2:ℤ)=0:=by
  intro q hq
  have o2:D1 u v (T4 q)=0:=by
   by_contra hne;exact hno3 ⟨w1,hw1,w2,hw2,q,hq,hne⟩
  have e1:c1*(q.1:ℤ)+c2*(q.2.1:ℤ)+c3*(q.2.2:ℤ)=0:=by dsimp [D1,T4,c1,c2,c3] at o2 ⊢;linarith
  have e0:g*(a1*(q.1:ℤ)+a2*(q.2.1:ℤ)+a3*(q.2.2:ℤ))=0:=by linear_combination (q.1:ℤ)*q3+(q.2.1:ℤ)*q2+(q.2.2:ℤ)*q1+e1
  exact (mul_eq_zero.mp e0).resolve_left v0.ne'
 have z9:=mf.mp ht;have v2:=mpd.mp z9.1;have w3:=mpd.mp v2.2;have q6:=mfo.mp v2.1;have q5:=mfo.mp w3.1;have q4:=mfo.mp w3.2
 have v1:(0:E) < (P:E):=by exact_mod_cast hP
 let Ma:E:=max |(a1:E)| (max |(a2:E)| |(a3:E)|)
 have q8:∀ A_bd:E,0 < A_bd -> (∀ q∈Q,((t.1:E)^2*(q.1:E)<=A_bd) /\ ((t.2.1:E)^2*(q.2.1:E)<=A_bd) /\ ((t.2.2:E)^2*(q.2.2:E)<=A_bd)) -> (Q.card:E)<=100*A_bd*(H:E)/((P:E)^4*Ma):=by
  intro A_bd hAbd hQbd
  have u4:a1≠0\/a2≠0\/a3≠0:=by
   rcases u3 with h | h | h
   · left;intro h0;rw [h0,mul_zero] at q3;exact h q3.symm
   · right;left;intro h0;rw [h0,mul_zero] at q2;exact h q2.symm
   · right;right;intro h0;rw [h0,mul_zero] at q1;exact h q1.symm
  have v8:∀ (p1 p2 p3:ℕ) (b1 b2 b3:ℤ) (perm:ℕ × ℕ × ℕ->ℤ × ℤ × ℤ),P<=p1->P<=p2->P<=p3 -> Function.Injective perm -> b1≠0->|(b1:E)| = Ma -> Int.gcd (Int.gcd b1 b2:ℤ) b3=1 -> (∀ q∈Q,b1*(perm q).1+b2*(perm q).2.1+b3*(perm q).2.2=0) -> (∀ q∈Q,|((p3:E)^2)*((perm q).2.2:E)| <= A_bd /\
            |((p2:E)^2)*((perm q).2.1:E)-((p3:E)^2)*((perm q).2.2:E)| <= (H:E) /\
            |((p1:E)^2)*((perm q).1:E)-((p3:E)^2)*((perm q).2.2:E)| <= (H:E)) ->
     (let pu:=perm w1;let pv:=perm w2
      pu.2.1*pv.2.2-pu.2.2*pv.2.1≠0 \/
      pu.2.2*pv.1-pu.1*pv.2.2≠0 \/
      pu.1*pv.2.1-pu.2.1*pv.1≠0) ->
     (Q.card:E)<=100*A_bd*(H:E)/((P:E)^4*Ma):=by
   intro p1 p2 p3 b1 b2 b3 perm hp1 hp2 hp3 hinj hb1 hMa hpr hpl hbox hli;let S:=Q.image perm;have hcard:(Q.card:E)=(S.card:E):=by exact_mod_cast (cii Q hinj).symm
   have o1:=B4
     (p1:=(p1:E)^2) (p2:=(p2:E)^2) (p3:=(p3:E)^2)
     (A:=A_bd) (B:=(H:E))
     (pow_pos (by exact_mod_cast (show 0 < p1 by omega)) 2)
     (pow_pos (by exact_mod_cast (show 0 < p2 by omega)) 2)
     (pow_pos (by exact_mod_cast (show 0 < p3 by omega)) 2)
     hAbd (by positivity) b1 b2 b3 hb1 hpr S
     (by intro z hz;rcases mim.mp hz with ⟨q,hq,rfl⟩;exact hpl q hq)
     (by intro z hz;rcases mim.mp hz with ⟨q,hq,rfl⟩;exact hbox q hq)
     ⟨perm w1,Finset.mem_image_of_mem _ hw1,perm w2,Finset.mem_image_of_mem _ hw2,hli⟩
   rw [hMa] at o1;rw [hcard]
   have e2:(P:E)^4<=(p2:E)^2*(p3:E)^2:=by
     have h2:(P:E)^2<=(p2:E)^2:=pow_le_pow_left₀ v1.le (by exact_mod_cast hp2) 2;have h3:(P:E)^2<=(p3:E)^2:=pow_le_pow_left₀ v1.le (by exact_mod_cast hp3) 2
     calc
       (P:E)^4=(P:E)^2*(P:E)^2:=by ring
       _ <= (p2:E)^2*(p3:E)^2:=mul_le_mul h2 h3 (by positivity) (by positivity)
   have q7:0 < Ma:=by rw [← hMa];exact abs_pos.mpr (by exact_mod_cast hb1)
   have o3:(P:E)^4*Ma<=(p2:E)^2*(p3:E)^2*Ma :=mlr e2 q7.le
   calc
     (S.card:E)<=100*A_bd*(H:E)/((p2:E)^2*(p3:E)^2*Ma):=o1
     _ <= 100*A_bd*(H:E)/((P:E)^4*Ma) :=dll (by positivity) (by positivity) o3
  have w9:Int.gcd (Int.gcd a2 a1:ℤ) a3=1:=by rw [Int.gcd_comm a2 a1];exact v3
  have v9:Int.gcd (Int.gcd a3 a1:ℤ) a2=1:=by
   set d:=Int.gcd (Int.gcd a3 a1:ℤ) a2;have u8:(d:ℤ)∣a3:=(Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left a3 a1);have z0:(d:ℤ)∣a1:=(Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right a3 a1);have u9:(d:ℤ)∣a2:=Int.gcd_dvd_right _ _
   have u2:(d:ℤ)∣(Int.gcd a1 a2:ℤ):=Int.ofNat_dvd.mpr (Int.dvd_gcd z0 u9)
   have u1:d∣1:=by
     have:=Int.dvd_gcd u2 u8;rwa [v3] at this
   exact Nat.eq_one_of_dvd_one u1
  have q7:0 < Ma:=by
   dsimp [Ma];rcases u4 with h | h | h
   · exact ltl (abs_pos.mpr (by exact_mod_cast h)) (lml _ _)
   · exact ltl (abs_pos.mpr (by exact_mod_cast h)) (ltr (lml _ _) (lmr _ _))
   · exact ltl (abs_pos.mpr (by exact_mod_cast h)) (ltr (lmr _ _) (lmr _ _))
  rcases le_total |(a1:E)| (max |(a2:E)| |(a3:E)|) with h1_le | h1_ge
  ·
   rcases le_total |(a2:E)| |(a3:E)| with h2_le | h2_ge
   ·
     have o5:|(a3:E)| = Ma:=by dsimp [Ma];rw [max_eq_right h1_le,max_eq_right h2_le]
     have z5:a3≠0:=by intro h;rw [h,Int.cast_zero,abs_zero] at o5;linarith
     refine v8 t.2.2 t.1 t.2.1 a3 a1 a2 (fun q=>((q.2.2:ℤ),(q.1:ℤ),(q.2.1:ℤ)))
       q4.1 q6.1 q5.1 ?_ z5 o5 v9 ?_ ?_ ?_
     ·
       intro x y h;simp only [Prod.mk.injEq,Nat.cast_inj] at h;rcases x with ⟨x1,x2,x3⟩;rcases y with ⟨y1,y2,y3⟩;simp only [Prod.mk.injEq] at h ⊢;exact ⟨h.2.1,h.2.2,h.1⟩
     · intro q hq;have:=q9 q hq;linarith
     ·
       intro q hq;have hfl:=(mf.mp hq).2;have hqb:=hQbd q hq;refine ⟨?_,?_,?_⟩
       · dsimp only;rw [aon (by positivity)];exact hqb.2.1
       ·
        dsimp only;have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.1:ℤ)^2*(q.2.1:ℤ))| <= (H:ℤ):=hfl.2.2.2.2.2.1.le;exact_mod_cast h
       ·
        dsimp only;have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| <= (H:ℤ):=hfl.2.2.2.2.1.le;rw [abs_sub_comm];exact_mod_cast h
     ·
       dsimp [u,v,T4] at hcross ⊢;rcases hcross with h | h | h
       · right;left;exact h
       · right;right;exact h
       · left;exact h
   ·
     have o6:|(a2:E)| = Ma:=by dsimp [Ma];rw [max_eq_right h1_le,max_eq_left h2_ge]
     have z6:a2≠0:=by intro h;rw [h,Int.cast_zero,abs_zero] at o6;linarith
     refine v8 t.2.1 t.1 t.2.2 a2 a1 a3 (fun q=>((q.2.1:ℤ),(q.1:ℤ),(q.2.2:ℤ)))
       q5.1 q6.1 q4.1 ?_ z6 o6 w9 ?_ ?_ ?_
     ·
       intro x y h;simp only [Prod.mk.injEq,Nat.cast_inj] at h;rcases x with ⟨x1,x2,x3⟩;rcases y with ⟨y1,y2,y3⟩;simp only [Prod.mk.injEq] at h ⊢;exact ⟨h.2.1,h.1,h.2.2⟩
     · intro q hq;have:=q9 q hq;linarith
     ·
       intro q hq;have hfl:=(mf.mp hq).2;have hqb:=hQbd q hq;refine ⟨?_,?_,?_⟩
       · dsimp only;rw [aon (by positivity)];exact hqb.2.2
       ·
        dsimp only;have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| <= (H:ℤ):=hfl.2.2.2.1.le;exact_mod_cast h
       ·
        dsimp only;have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| <= (H:ℤ):=hfl.2.2.2.2.1.le;exact_mod_cast h
     ·
       dsimp [u,v,T4] at hcross ⊢;rcases hcross with h | h | h
       · right;left;intro h0;exact h (by linarith)
       · left;intro h0;exact h (by linarith)
       · right;right;intro h0;exact h (by linarith)
  ·
   have o7:|(a1:E)| = Ma:=by dsimp [Ma];rw [max_eq_left h1_ge]
   have z7:a1≠0:=by intro h;rw [h,Int.cast_zero,abs_zero] at o7;linarith
   refine v8 t.1 t.2.1 t.2.2 a1 a2 a3 T4
     q6.1 q5.1 q4.1 G5 z7 o7 v3 q9 ?_ hcross
   intro q hq;have hfl:=(mf.mp hq).2;have hqb:=hQbd q hq;refine ⟨?_,?_,?_⟩
   · dsimp [T4];rw [aon (by positivity)];exact hqb.2.2
   ·
     dsimp [T4];have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| <= (H:ℤ):=hfl.2.2.2.2.1.le;exact_mod_cast h
   ·
     dsimp [T4];have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| <= (H:ℤ):=hfl.2.2.2.1.le;exact_mod_cast h
 have e4:(Q.card:E)<=200*(N:E)*(H:E)/((P:E)^4*Ma):=by
  have h:=q8 (2*(N:E)) (by positivity) (by
   intro q hq;have hfl:=(mf.mp hq).2
   exact ⟨by exact_mod_cast hfl.1,by exact_mod_cast hfl.2.1,by exact_mod_cast hfl.2.2.1⟩)
  have e9:100*(2*(N:E))*(H:E)/((P:E)^4*Ma) = 200*(N:E)*(H:E)/((P:E)^4*Ma):=by ring
  linarith
 refine ⟨a1,a2,a3,v3,q9,e4,?_⟩;dsimp only;intro hAne;set A:ℤ:=a1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a2*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a3*(t.1:ℤ)^2*(t.2.1:ℤ)^2;have v4:0 < |(A:E)|:=abs_pos.mpr (by exact_mod_cast hAne)
 have q7:0 < Ma:=by
  dsimp [Ma]
  have u4:a1≠0\/a2≠0\/a3≠0:=by
   by_contra hall;push Not at hall
   have h0:A=0:=by dsimp [A];rw [hall.1,hall.2.1,hall.2.2];ring
   exact hAne h0
  rcases u4 with h | h | h
  · exact ltl (abs_pos.mpr (by exact_mod_cast h)) (lml _ _)
  · exact ltl (abs_pos.mpr (by exact_mod_cast h)) (ltr (lml _ _) (lmr _ _))
  · exact ltl (abs_pos.mpr (by exact_mod_cast h)) (ltr (lmr _ _) (lmr _ _))
 have e7:|(a1:E)| <= Ma:=lml _ _;have e6:|(a2:E)| <= Ma:=ltr (lml _ _) (lmr _ _);have e5:|(a3:E)| <= Ma:=ltr (lmr _ _) (lmr _ _)
 have z4:(t.1:E)^2<=4*(P:E)^2:=by
  have:(t.1:E)<=2*(P:E):=by exact_mod_cast q6.2.le
  nlinarith
 have z3:(t.2.1:E)^2<=4*(P:E)^2:=by
  have:(t.2.1:E)<=2*(P:E):=by exact_mod_cast q5.2.le
  nlinarith
 have z2:(t.2.2:E)^2<=4*(P:E)^2:=by
  have:(t.2.2:E)<=2*(P:E):=by exact_mod_cast q4.2.le
  nlinarith
 have z8:∀ q∈Q,((t.1:E)^2*(q.1:E)<=32*(P:E)^4*Ma*(H:E) / |(A:E)|) /\ ((t.2.1:E)^2*(q.2.1:E)<=32*(P:E)^4*Ma*(H:E) / |(A:E)|) /\ ((t.2.2:E)^2*(q.2.2:E)<=32*(P:E)^4*Ma*(H:E) / |(A:E)|):=by
  intro q hq;have hfl:=(mf.mp hq).2;have z1:(a1:E)*(q.1:E)+(a2:E)*(q.2.1:E)+(a3:E)*(q.2.2:E)=0:=by exact_mod_cast q9 q hq
  have j1:|(t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E)| <= (H:E):=by exact_mod_cast hfl.2.2.2.1.le
  have j0:|(t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E)| <= (H:E):=by exact_mod_cast hfl.2.2.2.2.1.le
  have j2:|(t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E)| <= (H:E):=by exact_mod_cast hfl.2.2.2.2.2.1.le
  have w0:(A:E)=(a1:E)*(t.2.1:E)^2*(t.2.2:E)^2 + (a2:E)*(t.1:E)^2*(t.2.2:E)^2+(a3:E)*(t.1:E)^2*(t.2.1:E)^2:=by dsimp [A];push_cast;ring
  have q0:∀ (p_k q_k:E),0<=q_k->p_k^2<=4*(P:E)^2 ->
     |(A:E)*q_k| <= 8*(P:E)^2*Ma*(H:E) ->
     p_k^2*q_k<=32*(P:E)^4*Ma*(H:E) / |(A:E)|:=by
   intro pk qk hqk hpk hAq;rw [abs_mul,aon hqk] at hAq;rw [le_div_iff₀ v4]
   calc
     pk^2*qk * |(A:E)| = pk^2*(|(A:E)| * qk):=by ring
     _ <= (4*(P:E)^2)*(8*(P:E)^2*Ma*(H:E)) :=mul_le_mul hpk hAq (by positivity) (by positivity)
     _ = 32*(P:E)^4*Ma*(H:E):=by ring
  refine ⟨q0 (t.1:E) (q.1:E) (ncn _) z4 ?_,q0 (t.2.1:E) (q.2.1:E) (ncn _) z3 ?_,q0 (t.2.2:E) (q.2.2:E) (ncn _) z2 ?_⟩
  ·
   have hid:(A:E)*(q.1:E) = (a2:E)*(t.2.2:E)^2*((t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E)) + (a3:E)*(t.2.1:E)^2*((t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E)):=by rw [w0];linear_combination (t.2.1:E)^2*(t.2.2:E)^2*z1
   rw [hid]
   calc
     _ <= |(a2:E)*(t.2.2:E)^2*((t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E))| +
        |(a3:E)*(t.2.1:E)^2*((t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E))|:=abs_add_le _ _
     _ = |(a2:E)| * (t.2.2:E)^2 * |(t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E)| +
        |(a3:E)| * (t.2.1:E)^2 * |(t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E)|:=by
       rw [abs_mul,abs_mul,abs_mul,abs_mul,aon (sq_nonneg (t.2.2:E)),aon (sq_nonneg (t.2.1:E))]
     _ <= Ma*(4*(P:E)^2)*(H:E)+Ma*(4*(P:E)^2)*(H:E):=by gcongr
     _ = 8*(P:E)^2*Ma*(H:E):=by ring
  ·
   have hid:(A:E)*(q.2.1:E) = (a1:E)*(t.2.2:E)^2*((t.2.1:E)^2*(q.2.1:E)-(t.1:E)^2*(q.1:E)) + (a3:E)*(t.1:E)^2*((t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E)):=by rw [w0];linear_combination (t.1:E)^2*(t.2.2:E)^2*z1
   rw [hid]
   calc
     _ <= |(a1:E)*(t.2.2:E)^2*((t.2.1:E)^2*(q.2.1:E)-(t.1:E)^2*(q.1:E))| +
        |(a3:E)*(t.1:E)^2*((t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E))|:=abs_add_le _ _
     _ = |(a1:E)| * (t.2.2:E)^2 * |(t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E)| +
        |(a3:E)| * (t.1:E)^2 * |(t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E)|:=by
       rw [abs_mul,abs_mul,abs_mul,abs_mul,aon (sq_nonneg (t.2.2:E)),aon (sq_nonneg (t.1:E)),abs_sub_comm ((t.2.1:E)^2*(q.2.1:E)) ((t.1:E)^2*(q.1:E))]
     _ <= Ma*(4*(P:E)^2)*(H:E)+Ma*(4*(P:E)^2)*(H:E):=by gcongr
     _ = 8*(P:E)^2*Ma*(H:E):=by ring
  ·
   have hid:(A:E)*(q.2.2:E) = (a1:E)*(t.2.1:E)^2*((t.2.2:E)^2*(q.2.2:E)-(t.1:E)^2*(q.1:E)) + (a2:E)*(t.1:E)^2*((t.2.2:E)^2*(q.2.2:E)-(t.2.1:E)^2*(q.2.1:E)):=by rw [w0];linear_combination (t.1:E)^2*(t.2.1:E)^2*z1
   rw [hid]
   calc
     _ <= |(a1:E)*(t.2.1:E)^2*((t.2.2:E)^2*(q.2.2:E)-(t.1:E)^2*(q.1:E))| +
        |(a2:E)*(t.1:E)^2*((t.2.2:E)^2*(q.2.2:E)-(t.2.1:E)^2*(q.2.1:E))|:=abs_add_le _ _
     _ = |(a1:E)| * (t.2.1:E)^2 * |(t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E)| +
        |(a2:E)| * (t.1:E)^2 * |(t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E)|:=by
       rw [abs_mul,abs_mul,abs_mul,abs_mul,aon (sq_nonneg (t.2.1:E)),aon (sq_nonneg (t.1:E)),abs_sub_comm ((t.2.2:E)^2*(q.2.2:E)) ((t.1:E)^2*(q.1:E)),abs_sub_comm ((t.2.2:E)^2*(q.2.2:E)) ((t.2.1:E)^2*(q.2.1:E))]
     _ <= Ma*(4*(P:E)^2)*(H:E)+Ma*(4*(P:E)^2)*(H:E):=by gcongr
     _ = 8*(P:E)^2*Ma*(H:E):=by ring
 have o4:=q8 (32*(P:E)^4*Ma*(H:E) / |(A:E)|) (by positivity) z8;have o0:100*(32*(P:E)^4*Ma*(H:E) / |(A:E)|)*(H:E)/((P:E)^4*Ma) = 3200*(H:E)^2 / |(A:E)|:=by field_simp [v1.ne',q7.ne',v4.ne'];ring
 rw [o0] at o4;exact o4
set_option maxHeartbeats 800000 in
lemma H9 {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:4<=P) (hHP:H<=4*P) :
  (∑ t∈(T6 P).filter (fun t=>R7 (T2 N H P D D' t)),((T2 N H P D D' t).card:E)) <= 200*(N:E)*(H:E)/(P:E)^3 + 200000*(H:E)^3 + min (10^7*(N:E)*(H:E)/(P:E)^(3/2:E))
      (4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E)):=by
 classical
 let R2:=(T6 P).filter (fun t=>R7 (T2 N H P D D' t));have q0:(0:E) < (P:E):=by exact_mod_cast (show 0 < P by omega)
 have j5:(0:E) < (N:E):=by exact_mod_cast hN
 have o0:(0:E) < (H:E):=by exact_mod_cast hH
 have hex:∀ t∈R2,∃ a:ℤ × ℤ × ℤ,Int.gcd (Int.gcd a.1 a.2.1:ℤ) a.2.2=1 /\ (∀ q∈T2 N H P D D' t,a.1*(q.1:ℤ)+a.2.1*(q.2.1:ℤ)+a.2.2*(q.2.2:ℤ)=0) /\ ((T2 N H P D D' t).card:E) <= 200*(N:E)*(H:E)/((P:E)^4*max |(a.1:E)| (max |(a.2.1:E)| |(a.2.2:E)|)) /\ (let A:ℤ:=a.1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.1*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.2*(t.1:ℤ)^2*(t.2.1:ℤ)^2
    A≠0->((T2 N H P D D' t).card:E)<=3200*(H:E)^2 / |(A:E)|):=by
  intro t ht;rcases mf.mp ht with ⟨ht_pr,hrk2⟩;obtain ⟨a1,a2,a3,h1,h2,h3,h4⟩:=G9 hN hH (by omega) ht_pr hrk2;exact ⟨(a1,a2,a3),h1,h2,h3,h4⟩
 let normOf:(ℕ × ℕ × ℕ)->ℤ × ℤ × ℤ:=fun t=>if h:t∈R2 then Classical.choose (hex t h) else (0,0,0)
 have q5:∀ t∈R2,
   let a:=normOf t
   Int.gcd (Int.gcd a.1 a.2.1:ℤ) a.2.2=1 /\
   (∀ q∈T2 N H P D D' t,a.1*(q.1:ℤ)+a.2.1*(q.2.1:ℤ)+a.2.2*(q.2.2:ℤ)=0) /\
   ((T2 N H P D D' t).card:E) <= 200*(N:E)*(H:E)/((P:E)^4*max |(a.1:E)| (max |(a.2.1:E)| |(a.2.2:E)|)) /\
   (let A:ℤ:=a.1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.1*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.2*(t.1:ℤ)^2*(t.2.1:ℤ)^2
    A≠0->((T2 N H P D D' t).card:E)<=3200*(H:E)^2 / |(A:E)|):=by
  intro t ht;simp only [normOf,ht,↓reduceDIte];exact Classical.choose_spec (hex t ht)
 let A_of:(ℕ × ℕ × ℕ)->ℤ:=fun t =>
  let a:=normOf t
  a.1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 +
  a.2.1*(t.1:ℤ)^2*(t.2.2:ℤ)^2 +
  a.2.2*(t.1:ℤ)^2*(t.2.1:ℤ)^2
 let M_of:(ℕ × ℕ × ℕ)->ℤ:=fun t =>
  let a:=normOf t
  max |a.1| (max |a.2.1| |a.2.2|)
 let R2_big:=R2.filter (fun t=>(P:ℤ)^2<=M_of t);let R2_small:=R2.filter (fun t=>¬ ((P:ℤ)^2<=M_of t));let R2_zero:=R2_small.filter (fun t=>(normOf t).1*(normOf t).2.1*(normOf t).2.2=0)
 let R2_main:=R2_small.filter (fun t=>(normOf t).1*(normOf t).2.1*(normOf t).2.2≠0)
 have r9:∑ t∈R2,((T2 N H P D D' t).card:E) = (∑ t∈R2_big,((T2 N H P D D' t).card:E)) + (∑ t∈R2_zero,((T2 N H P D D' t).card:E)) + (∑ t∈R2_main,((T2 N H P D D' t).card:E)):=by
  rw [← Finset.sum_filter_add_sum_filter_not R2 (fun t=>(P:ℤ)^2<=M_of t)];rw [← Finset.sum_filter_add_sum_filter_not R2_small (fun t=>(normOf t).1*(normOf t).2.1*(normOf t).2.2=0)];ring
 have q3:∀ t∈R2_small,A_of t≠0:=by
  intro t ht hA0;rcases mf.mp ht with ⟨htR2,hMlt⟩
  push Not at hMlt
  have ht_pr:=(mf.mp htR2).1;have q4:=mf.mp ht_pr;have q2:=mpd.mp q4.1;have q1:=mpd.mp q2.2;have hsp:=q5 t htR2;set a:=normOf t
  have r0:a.1≠0\/a.2.1≠0\/a.2.2≠0:=by
   by_contra hall;push Not at hall
   have:=hsp.1;rw [hall.1,hall.2.1,hall.2.2] at this;simp at this
  have v7:∀ (pi pj pk:ℕ) (ai aj ak:ℤ),Nat.Prime pi->Nat.Prime pj->Nat.Prime pk->pi≠pj->pi≠pk -> ai*(pj:ℤ)^2*(pk:ℤ)^2+aj*(pi:ℤ)^2*(pk:ℤ)^2+ak*(pi:ℤ)^2*(pj:ℤ)^2=0 -> (pi:ℤ)^2∣ai:=by
   intro pi pj pk ai aj ak hpi hpj hpk hij hik hsum0;have h1:(pi:ℤ)^2∣ai*((pj:ℤ)^2*(pk:ℤ)^2) :=⟨-(aj*(pk:ℤ)^2+ak*(pj:ℤ)^2),by linarith⟩
   have k9:IsCoprime ((pi:ℤ)^2) ((pj:ℤ)^2) :=((Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hpi hpj).mpr hij)).pow_left).pow_right
   have k8:IsCoprime ((pi:ℤ)^2) ((pk:ℤ)^2) :=((Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hpi hpk).mpr hik)).pow_left).pow_right;exact (k9.mul_right k8).dvd_of_dvd_mul_right h1
  rcases r0 with h1 | h2 | h3
  ·
   have hd:=v7 t.1 t.2.1 t.2.2 a.1 a.2.1 a.2.2 q4.2.1 q4.2.2.1 q4.2.2.2.1
     q4.2.2.2.2.1 q4.2.2.2.2.2.1 hA0
   have hle:(t.1:ℤ)^2 <= |a.1|:=Int.le_of_dvd (abs_pos.mpr h1) (Q4 hd);have hp1:P<=t.1:=(mfo.mp q2.1).1;have j4:(P:ℤ)^2<=(t.1:ℤ)^2:=by nlinarith
   have hM:|a.1| <= M_of t:=lml _ _;omega
  ·
   have hd:=v7 t.2.1 t.1 t.2.2 a.2.1 a.1 a.2.2 q4.2.2.1 q4.2.1 q4.2.2.2.1
     q4.2.2.2.2.1.symm q4.2.2.2.2.2.2 (by dsimp [A_of] at hA0;linarith)
   have hle:(t.2.1:ℤ)^2 <= |a.2.1|:=Int.le_of_dvd (abs_pos.mpr h2) (Q4 hd);have hp2:P<=t.2.1:=(mfo.mp q1.1).1;have j4:(P:ℤ)^2<=(t.2.1:ℤ)^2:=by nlinarith
   have hM:|a.2.1| <= M_of t:=ltr (lml _ _) (lmr _ _);omega
  ·
   have hd:=v7 t.2.2 t.1 t.2.1 a.2.2 a.1 a.2.1 q4.2.2.2.1 q4.2.1 q4.2.2.1
     q4.2.2.2.2.2.1.symm q4.2.2.2.2.2.2.symm (by dsimp [A_of] at hA0;linarith)
   have hle:(t.2.2:ℤ)^2 <= |a.2.2|:=Int.le_of_dvd (abs_pos.mpr h3) (Q4 hd);have hp3:P<=t.2.2:=(mfo.mp q1.2).1;have j4:(P:ℤ)^2<=(t.2.2:ℤ)^2:=by nlinarith
   have hM:|a.2.2| <= M_of t:=ltr (lmr _ _) (lmr _ _);omega
 have y7:∑ t∈R2_big,((T2 N H P D D' t).card:E) <= 200*(N:E)*(H:E)/(P:E)^3:=by
  have w3:∀ t∈R2_big,((T2 N H P D D' t).card:E) <= 200*(N:E)*(H:E)/(P:E)^6:=by
   intro t ht;rcases mf.mp ht with ⟨htR2,hMge⟩;have hsp:=q5 t htR2
   have hMR:(P:E)^2<=max |((normOf t).1:E)| (max |((normOf t).2.1:E)| |((normOf t).2.2:E)|):=by
     have h1:(P:E)^2<=(M_of t:E):=by exact_mod_cast hMge
     have h2:(M_of t:E)=max |((normOf t).1:E)| (max |((normOf t).2.1:E)| |((normOf t).2.2:E)|):=by dsimp [M_of];push_cast;rfl
     linarith
   have z6:(P:E)^6<=(P:E)^4*max |((normOf t).1:E)| (max |((normOf t).2.1:E)| |((normOf t).2.2:E)|):=by
     calc
      (P:E)^6=(P:E)^4*(P:E)^2:=by ring
      _ <= _:=mll hMR (by positivity)
   exact hsp.2.2.1.trans (dll (by positivity) (pow_pos q0 6) z6)
  calc
   _ <= ∑ _t∈R2_big,(200*(N:E)*(H:E)/(P:E)^6):=sls w3
   _ = (R2_big.card:E)*(200*(N:E)*(H:E)/(P:E)^6):=by simp
   _ <= (P:E)^3*(200*(N:E)*(H:E)/(P:E)^6):=by
     have h1:(R2_big.card:E)<=((T6 P).card:E):=by exact_mod_cast (card_filter_le _ _).trans (card_filter_le _ _)
     exact mlr (h1.trans (L6 P)) (by positivity)
   _ = 200*(N:E)*(H:E)/(P:E)^3:=by field_simp [q0.ne']
 have y3:∑ t∈R2_zero,((T2 N H P D D' t).card:E)<=200000*(H:E)^3:=by
  by_cases hne:R2_zero.Nonempty
  ·
   have w3:∀ t∈R2_zero,((T2 N H P D D' t).card:E)<=3200*(H:E)^2/(P:E)^2:=by
     intro t ht;rcases mf.mp ht with ⟨ht_sm,hprod0⟩;have htR2:t∈R2:=(mf.mp ht_sm).1;have v2:A_of t≠0:=q3 t ht_sm;have hsp:=q5 t htR2;have q2:=mpd.mp (mf.mp (mf.mp htR2).1).1
     have q1:=mpd.mp q2.2
     have r6:(P:E)^2 <= |(A_of t:E)|:=by
      rcases mul_eq_zero.mp hprod0 with h12 | h3
      ·
       rcases mul_eq_zero.mp h12 with h1 | h2
       ·
        have hd:(t.1:ℤ)^2∣A_of t :=⟨(normOf t).2.1*(t.2.2:ℤ)^2+(normOf t).2.2*(t.2.1:ℤ)^2,by dsimp [A_of];rw [h1];ring⟩;have hle:(t.1:ℤ)^2 <= |A_of t|:=Int.le_of_dvd (abs_pos.mpr v2) (Q4 hd);have hp:P<=t.1:=(mfo.mp q2.1).1
        have:(P:ℤ)^2 <= |A_of t|:=by nlinarith
        exact_mod_cast this
       ·
        have hd:(t.2.1:ℤ)^2∣A_of t :=⟨(normOf t).1*(t.2.2:ℤ)^2+(normOf t).2.2*(t.1:ℤ)^2,by dsimp [A_of];rw [h2];ring⟩;have hle:(t.2.1:ℤ)^2 <= |A_of t|:=Int.le_of_dvd (abs_pos.mpr v2) (Q4 hd);have hp:P<=t.2.1:=(mfo.mp q1.1).1
        have:(P:ℤ)^2 <= |A_of t|:=by nlinarith
        exact_mod_cast this
      ·
       have hd:(t.2.2:ℤ)^2∣A_of t :=⟨(normOf t).1*(t.2.1:ℤ)^2+(normOf t).2.1*(t.1:ℤ)^2,by dsimp [A_of];rw [h3];ring⟩;have hle:(t.2.2:ℤ)^2 <= |A_of t|:=Int.le_of_dvd (abs_pos.mpr v2) (Q4 hd);have hp:P<=t.2.2:=(mfo.mp q1.2).1
       have:(P:ℤ)^2 <= |A_of t|:=by nlinarith
       exact_mod_cast this
     exact (hsp.2.2.2 v2).trans (dll (by positivity) (sq_pos_of_pos q0) r6)
   have r2:(P:E)<=60*(H:E):=by
     rcases hne with ⟨t0,ht0⟩;have h1:=w3 t0 ht0;have hrk2:=(mf.mp (mf.mp (mf.mp ht0).1).1).2;rcases hrk2 with ⟨_,w1,hw1,_⟩;have o3:(1:E)<=((T2 N H P D D' t0).card:E):=by exact_mod_cast card_pos.mpr ⟨w1,hw1⟩
     have hsq:(P:E)^2<=3200*(H:E)^2:=by
      have:=(le_div_iff₀ (sq_pos_of_pos q0)).mp (o3.trans h1);linarith
     nlinarith [sq_nonneg ((P:E)-60*(H:E))]
   calc
     _ <= ∑ _t∈R2_zero,(3200*(H:E)^2/(P:E)^2):=sls w3
     _ = (R2_zero.card:E)*(3200*(H:E)^2/(P:E)^2):=by simp
     _ <= (P:E)^3*(3200*(H:E)^2/(P:E)^2):=by
      have h1:(R2_zero.card:E)<=((T6 P).card:E):=by exact_mod_cast ((card_filter_le _ _).trans (card_filter_le _ _)).trans (card_filter_le _ _)
      exact mlr (h1.trans (L6 P)) (by positivity)
     _ = 3200*(H:E)^2*(P:E):=by field_simp [q0.ne']
     _ <= 3200*(H:E)^2*(60*(H:E)):=mll r2 (by positivity)
     _ <= 200000*(H:E)^3:=by nlinarith [pow_pos o0 3]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty];positivity
 let Kmax:ℕ:=3200*H^2+1;let B_log:ℕ:=Nat.log 2 Kmax+2
 let layer:ℕ->Finset (ℕ × ℕ × ℕ):=fun k =>
  R2_main.filter (fun t=>2^k<=(T2 N H P D D' t).card /\ (T2 N H P D D' t).card < 2^(k+1))
 have q9:∑ t∈R2_main,((T2 N H P D D' t).card:E) <= ∑ k∈rg B_log,(2*(2:E)^k*((layer k).card:E)):=by
  have y1:R2_main=(rg B_log).biUnion layer:=by
   ext t;simp only [mbu,mrg,layer,mf];constructor
   ·
     intro ht;have hrk2:=(mf.mp (mf.mp (mf.mp ht).1).1).2;rcases hrk2 with ⟨_,w1,hw1,_⟩;have y5:1<=(T2 N H P D D' t).card:=card_pos.mpr ⟨w1,hw1⟩;have u2:A_of t≠0:=q3 t (mf.mp ht).1
     have j9:(1:E) <= |(A_of t:E)|:=by exact_mod_cast Int.one_le_abs u2
     have hsp:=q5 t (mf.mp (mf.mp ht).1).1;have z7:((T2 N H P D D' t).card:E)<=3200*(H:E)^2 :=(hsp.2.2.2 u2).trans (div_le_self (by positivity) j9)
     have u5:(T2 N H P D D' t).card<=Kmax:=by
      have:(T2 N H P D D' t).card<=3200*H^2:=by exact_mod_cast z7
      dsimp [Kmax];omega
     let k:=Nat.log 2 (T2 N H P D D' t).card;refine ⟨k,?_,ht,Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by norm_num) _⟩
     have:=Nat.log_mono_right (b:=2) u5
     dsimp [B_log];omega
   · rintro ⟨_,_,ht,_,_⟩;exact ht
  have k7:Set.PairwiseDisjoint (↑(rg B_log):Set ℕ) layer:=by
   intro k1 _ k2 _ hne;dsimp only [Function.onFun];rw [djl];intro t ht1 ht2;have h1:=(mf.mp ht1).2;have h2:=(mf.mp ht2).2;rcases lt_or_gt_of_ne hne with hlt | hgt
   ·
     have:2^(k1+1)<=2^k2:=Nat.pow_le_pow_right (by norm_num) (by omega)
     omega
   ·
     have:2^(k2+1)<=2^k1:=Nat.pow_le_pow_right (by norm_num) (by omega)
     omega
  rw [y1,sum_biUnion k7];apply sls;intro k _
  calc
   ∑ t∈layer k,((T2 N H P D D' t).card:E)
      <= ∑ _t∈layer k,(2*(2:E)^k):=by
     apply sls;intro t ht;have hlt:(T2 N H P D D' t).card<=2^(k+1):=(mf.mp ht).2.2.le
     have:((T2 N H P D D' t).card:E)<=(2:E)^(k+1):=by exact_mod_cast hlt
     rw [pow_succ'] at this;linarith
   _ = 2*(2:E)^k*((layer k).card:E):=by simp;ring
 have w4:∀ k,((layer k).card:E)<=(P:E)^3:=fun k =>
  (by exact_mod_cast (((card_filter_le _ _).trans (card_filter_le _ _)).trans
   (card_filter_le _ _)).trans (card_filter_le _ _):((layer k).card:E)<=((T6 P).card:E)).trans
   (L6 P)
 have q6:∀ k,∀ t∈layer k,(M_of t:E)<=200*(N:E)*(H:E)/((P:E)^4*(2:E)^k) /\
   |(A_of t:E)| <= 3200*(H:E)^2/(2:E)^k:=by
  intro k t ht;rcases mf.mp ht with ⟨ht_m,hge,_⟩;have ht_sm:t∈R2_small:=(mf.mp ht_m).1;have htR2:t∈R2:=(mf.mp ht_sm).1;have hsp:=q5 t htR2;have o7:(2:E)^k<=((T2 N H P D D' t).card:E):=by exact_mod_cast hge
  have v2:A_of t≠0:=q3 t ht_sm;have o6:0 < |(A_of t:E)|:=abs_pos.mpr (by exact_mod_cast v2);have z9:(M_of t:E)=max |((normOf t).1:E)| (max |((normOf t).2.1:E)| |((normOf t).2.2:E)|):=by dsimp [M_of];push_cast;rfl
  have r7:0 < (M_of t:E):=by
   have h1:(normOf t).1≠0:=by
     have:=(mf.mp ht_m).2
     intro h0;exact this (by rw [h0];simp)
   rw [z9];exact ltl (abs_pos.mpr (by exact_mod_cast h1)) (lml _ _)
  refine ⟨?_,?_⟩
  ·
   have h1:=o7.trans hsp.2.2.1;rw [← z9,le_div_iff₀ (by positivity)] at h1;rw [le_div_iff₀ (by positivity)];linarith
  ·
   have h1:=o7.trans (hsp.2.2.2 v2);rw [le_div_iff₀ o6] at h1;rw [le_div_iff₀ (by positivity)];linarith
 have u4:∀ k,((layer k).card:E) <= 4*10^11*(N:E)^2*(H:E)^2/((P:E)^6*((2:E)^k)^2):=by
  intro k;let K:E:=(2:E)^k;let Mmax:ℕ:=⌊200*(N:E)*(H:E)/((P:E)^4*K)⌋₊;let key:(ℕ × ℕ × ℕ)->ℕ × ℕ × ℤ × ℤ:=fun t=>(t.1,t.2.1,(normOf t).1,(normOf t).2.1)
  let Kset:=(Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P)) ×ˢ
     ((Finset.Icc (-(Mmax:ℤ)) (Mmax:ℤ)).erase 0)×ˢ((Finset.Icc (-(Mmax:ℤ)) (Mmax:ℤ)).erase 0)
  by_cases hM0:Mmax=0
  ·
   have e8:layer k=∅:=by
     rw [Finset.eq_empty_iff_forall_notMem];intro t ht;have hM:=(q6 k t ht).1
     have k4:200*(N:E)*(H:E)/((P:E)^4*K) < 1:=by
      have:=Nat.floor_eq_zero.mp hM0;exact this
     have q7:(normOf t).1≠0:=by
      have:=(mf.mp (mf.mp ht).1).2
      intro h0;exact this (by rw [h0];simp)
     have o3:(1:E)<=(M_of t:E):=by
      have:(1:ℤ) <= |(normOf t).1|:=Int.one_le_abs q7
      have:(1:ℤ)<=M_of t:=ltr this (lml _ _)
      exact_mod_cast this
     linarith
   rw [e8,Finset.card_empty,Nat.cast_zero];positivity
  ·
   have u6:1<=Mmax:=Nat.pos_of_ne_zero hM0;have v4:(Mmax:E)<=200*(N:E)*(H:E)/((P:E)^4*K) :=Nat.floor_le (by positivity)
   have v0:∀ t∈layer k,key t∈Kset:=by
     intro t ht;have ht_pr:=(mf.mp (mf.mp (mf.mp (mf.mp ht).1).1).1).1;have q2:=mpd.mp (mf.mp ht_pr).1;have q1:=mpd.mp q2.2;have hM:=(q6 k t ht).1
     have v1:M_of t<=(Mmax:ℤ):=by
      have h1:(M_of t:E)<=200*(N:E)*(H:E)/((P:E)^4*K):=hM;have hnn:(0:ℤ)<=M_of t:=ltr (abs_nonneg _) (lml _ _);have q8:((M_of t).toNat:E)=(M_of t:E):=by exact_mod_cast Int.toNat_of_nonneg hnn
      have h2:(M_of t).toNat<=Mmax:=Nat.le_floor (by rw [q8];exact h1);omega
     have j3:|(normOf t).1| <= (Mmax:ℤ):=ltr (lml _ _) v1;have j1:|(normOf t).2.1| <= (Mmax:ℤ):=ltr (ltr (lml _ _) (lmr _ _)) v1
     have q7:(normOf t).1≠0:=by
      have:=(mf.mp (mf.mp ht).1).2
      intro h0;exact this (by rw [h0];simp)
     have j0:(normOf t).2.1≠0:=by
      have:=(mf.mp (mf.mp ht).1).2
      intro h0;exact this (by rw [h0];simp)
     simp only [Kset,key,mpd,mem_erase,mfc];exact ⟨q2.1,q1.1,⟨q7,abs_le.mp j3⟩,⟨j0,abs_le.mp j1⟩⟩
   have o5:∀ w∈Kset,((layer k).filter (fun t=>key t=w)).card<=2*10^6:=by
     intro w _;let F:=(layer k).filter (fun t=>key t=w);let α0:E:=-((w.2.2.1:E)/(w.1:E)^2+(w.2.2.2:E)/(w.2.1:E)^2)
     have r4:∀ t∈F,|((normOf t).2.2:E)/(t.2.2:E)^2-α0| <= 3200*(H:E)^2/(K*(P:E)^6):=by
      intro t ht;rcases mf.mp ht with ⟨ht_lk,hkw⟩;have ht_pr:=(mf.mp (mf.mp (mf.mp (mf.mp ht_lk).1).1).1).1;have q2:=mpd.mp (mf.mp ht_pr).1;have q1:=mpd.mp q2.2
      have hp1:(P:E)<=(t.1:E):=by exact_mod_cast (mfo.mp q2.1).1
      have hp2:(P:E)<=(t.2.1:E):=by exact_mod_cast (mfo.mp q1.1).1
      have hp3:(P:E)<=(t.2.2:E):=by exact_mod_cast (mfo.mp q1.2).1
      have u1:(0:E) < (t.1:E):=ltl q0 hp1;have u0:(0:E) < (t.2.1:E):=ltl q0 hp2;have v9:(0:E) < (t.2.2:E):=ltl q0 hp3
      have heq:((normOf t).2.2:E)/(t.2.2:E)^2-α0 = (A_of t:E)/((t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2):=by
       have hw1:w.1=t.1:=congrArg Prod.fst hkw.symm;have hw2:w.2.1=t.2.1:=congrArg (fun x=>x.2.1) hkw.symm;have hw3:w.2.2.1=(normOf t).1:=congrArg (fun x=>x.2.2.1) hkw.symm;have hw4:w.2.2.2=(normOf t).2.1:=congrArg (fun x=>x.2.2.2) hkw.symm
       dsimp [α0,A_of];rw [hw1,hw2,hw3,hw4];push_cast;field_simp [u1.ne',u0.ne',v9.ne'];ring
      have z5:0 < (t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2 :=mul_pos (mul_pos (sq_pos_of_pos u1) (sq_pos_of_pos u0)) (sq_pos_of_pos v9);rw [heq,abs_div,aop z5];have hA:=(q6 k t ht_lk).2
      have z6:(P:E)^6<=(t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2:=by
       have h12:(P:E)^4<=(t.1:E)^2*(t.2.1:E)^2:=by
        calc
          (P:E)^4=(P:E)^2*(P:E)^2:=by ring
          _ <= (t.1:E)^2*(t.2.1:E)^2 :=mul_le_mul (pow_le_pow_left₀ q0.le hp1 2) (pow_le_pow_left₀ q0.le hp2 2) (by positivity) (by positivity)
       calc
        (P:E)^6=(P:E)^4*(P:E)^2:=by ring
        _ <= _:=mul_le_mul h12 (pow_le_pow_left₀ q0.le hp3 2) (by positivity) (by positivity)
      calc
       |(A_of t:E)| / ((t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2)
          <= (3200*(H:E)^2/K)/(P:E)^6 :=
        div_le_div₀ (by positivity) hA (pow_pos q0 6) z6
       _ = 3200*(H:E)^2/(K*(P:E)^6):=by ring
     have j7:∀ t1∈F,∀ t2∈F,t1≠t2 -> 1/(16*(P:E)^4) <= |((normOf t1).2.2:E)/(t1.2.2:E)^2 -
        ((normOf t2).2.2:E)/(t2.2.2:E)^2|:=by
      intro t1 ht1 t2 ht2 hne;rcases mf.mp ht1 with ⟨ht1_lk,hkw1⟩;rcases mf.mp ht2 with ⟨ht2_lk,hkw2⟩;have o9:=(mf.mp (mf.mp (mf.mp (mf.mp ht1_lk).1).1).1).1
      have o8:=(mf.mp (mf.mp (mf.mp (mf.mp ht2_lk).1).1).1).1;have k6:=mf.mp o9;have k5:=mf.mp o8;have w0:=mfo.mp (mpd.mp (mpd.mp k6.1).2).2
      have w7:=mfo.mp (mpd.mp (mpd.mp k5.1).2).2
      have e2:t1.2.2≠t2.2.2:=by
       intro heq;apply hne;have hkw:key t1=key t2:=hkw1.trans hkw2.symm;rcases t1 with ⟨a1,b1,c1⟩;rcases t2 with ⟨a2,b2,c2⟩;simp only [key,Prod.mk.injEq] at hkw heq ⊢;exact ⟨hkw.1,hkw.2.1,heq⟩
      have z8:(normOf t1).2.2≠0:=by
       have:=(mf.mp (mf.mp ht1_lk).1).2
       intro h0;exact this (by rw [h0];simp)
      have r1:|(normOf t1).2.2| < (P:ℤ)^2:=by
       have hlt:M_of t1 < (P:ℤ)^2:=lt_of_not_ge (mf.mp (mf.mp (mf.mp ht1_lk).1).1).2
       have:|(normOf t1).2.2| <= M_of t1:=ltr (lmr _ _) (lmr _ _)
       omega
      have o2:(normOf t1).2.2*(t2.2.2:ℤ)^2-(normOf t2).2.2*(t1.2.2:ℤ)^2≠0:=by
       intro h0;have hd:(t1.2.2:ℤ)^2∣(normOf t1).2.2*(t2.2.2:ℤ)^2:=⟨(normOf t2).2.2,by linarith⟩
       have y2:IsCoprime ((t1.2.2:ℤ)^2) ((t2.2.2:ℤ)^2) :=((Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes k6.2.2.2.1 k5.2.2.2.1).mpr e2)).pow_left).pow_right;have hd1:(t1.2.2:ℤ)^2∣(normOf t1).2.2:=y2.dvd_of_dvd_mul_right hd
       have hle:(t1.2.2:ℤ)^2 <= |(normOf t1).2.2|:=Int.le_of_dvd (abs_pos.mpr z8) (Q4 hd1);have j4:(P:ℤ)^2<=(t1.2.2:ℤ)^2:=by have:=w0.1;nlinarith
       omega
      have z1:(1:E) <= |((normOf t1).2.2:E)*(t2.2.2:E)^2-((normOf t2).2.2:E)*(t1.2.2:E)^2|:=by
       have:(1:ℤ) <= |(normOf t1).2.2*(t2.2.2:ℤ)^2-(normOf t2).2.2*(t1.2.2:ℤ)^2| :=Int.one_le_abs o2
       exact_mod_cast this
      have w8:(0:E) < (t1.2.2:E):=by exact_mod_cast (show 0 < t1.2.2 by have:=w0.1;omega)
      have w6:(0:E) < (t2.2.2:E):=by exact_mod_cast (show 0 < t2.2.2 by have:=w7.1;omega)
      have z4:((normOf t1).2.2:E)/(t1.2.2:E)^2-((normOf t2).2.2:E)/(t2.2.2:E)^2 = (((normOf t1).2.2:E)*(t2.2.2:E)^2-((normOf t2).2.2:E)*(t1.2.2:E)^2) / ((t1.2.2:E)^2*(t2.2.2:E)^2):=by field_simp [w8.ne',w6.ne']
      have w9:0 < (t1.2.2:E)^2*(t2.2.2:E)^2 :=mul_pos (sq_pos_of_pos w8) (sq_pos_of_pos w6);rw [z4,abs_div,aop w9]
      have z6:(t1.2.2:E)^2*(t2.2.2:E)^2<=16*(P:E)^4:=by
       have h1:(t1.2.2:E)^2<=4*(P:E)^2:=by
        have:(t1.2.2:E)<=2*(P:E):=by exact_mod_cast w0.2.le
        nlinarith
       have h2:(t2.2.2:E)^2<=4*(P:E)^2:=by
        have:(t2.2.2:E)<=2*(P:E):=by exact_mod_cast w7.2.le
        nlinarith
       calc
        _ <= (4*(P:E)^2)*(4*(P:E)^2):=mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 16*(P:E)^4:=by ring
      exact div_le_div₀ (by norm_num) z1 w9 z6
     have u9:=R6 F (fun t=>((normOf t).2.2:E)/(t.2.2:E)^2)
      (by positivity) (by positivity) r4 j7
     have e9:1+2*(3200*(H:E)^2/(K*(P:E)^6))/(1/(16*(P:E)^4))<=2*10^6:=by
      have j6:(1:E)<=K:=one_le_pow₀ (by norm_num:(1:E)<=2);have y4:(H:E)<=4*(P:E):=by exact_mod_cast hHP
      have y8:(H:E)^2/(P:E)^2<=16:=by rw [div_le_iff₀ (sq_pos_of_pos q0)];nlinarith
      have v5:2*(3200*(H:E)^2/(K*(P:E)^6))/(1/(16*(P:E)^4)) = 102400*((H:E)^2/(P:E)^2)/K:=by field_simp [q0.ne',(by positivity:K≠0)];ring
      rw [v5]
      have y6:102400*((H:E)^2/(P:E)^2)/K<=102400*16:=by
       calc
        _ <= 102400*((H:E)^2/(P:E)^2):=div_le_self (by positivity) j6
        _ <= 102400*16:=by linarith
      linarith
     have r3:(F.card:E)<=2*10^6:=u9.trans e9;exact_mod_cast r3
   have z0:(layer k).card=∑ w∈Kset,((layer k).filter (fun t=>key t=w)).card:=by
     rw [← card_biUnion]
     ·
      congr 1;ext t;simp only [mbu,mf];constructor
      · intro ht;exact ⟨key t,v0 t ht,ht,rfl⟩
      · rintro ⟨_,_,ht,_⟩;exact ht
     ·
      intro w1 _ w2 _ hne;dsimp only [Function.onFun];rw [djl];intro t h1 h2;exact hne ((mf.mp h1).2.symm.trans (mf.mp h2).2)
   have w5:(Kset.card:E)<=4*(P:E)^2*(Mmax:E)^2:=by
     have v6:((Finset.Icc (-(Mmax:ℤ)) (Mmax:ℤ)).erase 0).card=2*Mmax:=by
      rw [card_erase_of_mem (mfc.mpr ⟨by omega,by omega⟩),Int.card_Icc];omega
     have h1:Kset.card=P*(P*((2*Mmax)*(2*Mmax))):=by
      simp only [Kset,card_product,Nat.card_Ico,v6];have h2P:2*P-P=P:=by omega
      rw [h2P]
     have h2:Kset.card=4*P^2*Mmax^2:=by rw [h1];ring
     exact_mod_cast h2.le
   have r8:((layer k).card:E)<=(Kset.card:E)*(2*10^6:E):=by
     rw [z0,Nat.cast_sum]
     calc
      _ <= ∑ _w∈Kset,(2*10^6:E):=sls (fun w hw=>by exact_mod_cast o5 w hw)
      _ = _:=by simp
   calc
     ((layer k).card:E)<=4*(P:E)^2*(Mmax:E)^2*(2*10^6):=by
      have:=mlr w5 (by norm_num:(0:E)<=2*10^6)
      linarith
     _ <= 4*(P:E)^2*(200*(N:E)*(H:E)/((P:E)^4*K))^2*(2*10^6):=by
      have:=pow_le_pow_left₀ (ncn Mmax) v4 2
      gcongr
     _ = (32*10^10:E)*((N:E)^2*(H:E)^2/((P:E)^6*K^2)):=by field_simp [q0.ne',(by positivity:K≠0)];ring
     _ <= (4*10^11:E)*((N:E)^2*(H:E)^2/((P:E)^6*K^2)) :=mlr (by norm_num) (by positivity)
     _ = 4*10^11*(N:E)^2*(H:E)^2/((P:E)^6*K^2):=by ring
 have u3:∀ k,((layer k).card:E) <= 2*10^7*(N:E)*(H:E)^3/((P:E)^2*((2:E)^k)^2):=by
  intro k;let K:E:=(2:E)^k;let Mmax:ℕ:=⌊200*(N:E)*(H:E)/((P:E)^4*K)⌋₊;let Amax:ℕ:=⌊3200*(H:E)^2/K⌋₊
  by_cases hMA0:Mmax=0\/Amax=0
  ·
   have e8:layer k=∅:=by
     rw [Finset.eq_empty_iff_forall_notMem];intro t ht;have hMA:=q6 k t ht;rcases hMA0 with hM0 | hA0
     ·
      have k4:200*(N:E)*(H:E)/((P:E)^4*K) < 1:=Nat.floor_eq_zero.mp hM0
      have q7:(normOf t).1≠0:=by
       have:=(mf.mp (mf.mp ht).1).2
       intro h0;exact this (by rw [h0];simp)
      have o3:(1:E)<=(M_of t:E):=by
       have:(1:ℤ)<=M_of t:=ltr (Int.one_le_abs q7) (lml _ _)
       exact_mod_cast this
      linarith
     ·
      have k4:3200*(H:E)^2/K < 1:=Nat.floor_eq_zero.mp hA0;have v2:A_of t≠0:=q3 t (mf.mp (mf.mp ht).1).1;have o3:(1:E) <= |(A_of t:E)|:=by exact_mod_cast Int.one_le_abs v2
      linarith
   rw [e8,Finset.card_empty,Nat.cast_zero];positivity
  ·
   push Not at hMA0
   have u6:1<=Mmax:=Nat.pos_of_ne_zero hMA0.1;have k3:1<=Amax:=Nat.pos_of_ne_zero hMA0.2;have v4:(Mmax:E)<=200*(N:E)*(H:E)/((P:E)^4*K):=Nat.floor_le (by positivity);have r5:(Amax:E)<=3200*(H:E)^2/K:=Nat.floor_le (by positivity)
   let key:(ℕ × ℕ × ℕ)->ℕ × ℕ × ℤ × ℤ:=fun t=>(t.1,t.2.1,(normOf t).1,A_of t)
   let Kset:=(Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P)) ×ˢ
      ((Finset.Icc (-(Mmax:ℤ)) (Mmax:ℤ)).erase 0) ×ˢ
      ((Finset.Icc (-(Amax:ℤ)) (Amax:ℤ)).erase 0)
   have v0:∀ t∈layer k,key t∈Kset:=by
     intro t ht;have ht_pr:=(mf.mp (mf.mp (mf.mp (mf.mp ht).1).1).1).1;have q2:=mpd.mp (mf.mp ht_pr).1;have q1:=mpd.mp q2.2;have hMA:=q6 k t ht
     have v1:M_of t<=(Mmax:ℤ):=by
      have hnn:(0:ℤ)<=M_of t:=ltr (abs_nonneg _) (lml _ _);have q8:((M_of t).toNat:E)=(M_of t:E):=by exact_mod_cast Int.toNat_of_nonneg hnn
      have h2:(M_of t).toNat<=Mmax:=Nat.le_floor (by rw [q8];exact hMA.1);omega
     have j8:|A_of t| <= (Amax:ℤ):=by
      have hnn:(0:ℤ) <= |A_of t|:=abs_nonneg _
      have q8:((|A_of t|).toNat:E) = |(A_of t:E)|:=by
       have h1:((|A_of t|).toNat:E)=((|A_of t|:ℤ):E):=by exact_mod_cast Int.toNat_of_nonneg hnn
       rw [h1];exact Int.cast_abs
      have h2:(|A_of t|).toNat<=Amax:=Nat.le_floor (by rw [q8];exact hMA.2);omega
     have q7:(normOf t).1≠0:=by
      have:=(mf.mp (mf.mp ht).1).2
      intro h0;exact this (by rw [h0];simp)
     have u2:A_of t≠0:=q3 t (mf.mp (mf.mp ht).1).1;simp only [Kset,key,mpd,mem_erase,mfc];exact ⟨q2.1,q1.1,⟨q7,abs_le.mp (ltr (lml _ _) v1)⟩,⟨u2,abs_le.mp j8⟩⟩
   have o4:∀ w∈Kset,((layer k).filter (fun t=>key t=w)).card<=2:=by
     intro w hw;let F:=(layer k).filter (fun t=>key t=w)
     by_cases hne:F.Nonempty
     ·
      rcases hne with ⟨t0,ht0⟩;have u7:=(mf.mp ht0).1;have e6:=(mf.mp ht0).2;have e0:=(mf.mp (mf.mp (mf.mp (mf.mp u7).1).1).1).1;have e7:=mf.mp e0
      have hw1:w.1=t0.1:=congrArg Prod.fst e6.symm;have hw2:w.2.1=t0.2.1:=congrArg (fun x=>x.2.1) e6.symm;have hw3:w.2.2.1=(normOf t0).1:=congrArg (fun x=>x.2.2.1) e6.symm;have o1:w.1∈Finset.Ico P (2*P):=(mpd.mp hw).1
      have e4:Nat.Prime w.1:=hw1 ▸ e7.2.1;have e3:Nat.Prime w.2.1:=hw2 ▸ e7.2.2.1;have h12:w.1≠w.2.1:=by rw [hw1,hw2];exact e7.2.2.2.2.1
      have q7:w.2.2.1≠0:=(mem_erase.mp (mpd.mp (mpd.mp (mpd.mp hw).2).2).1).1
      have j2:|w.2.2.1| < (P:ℤ)^2:=by
       rw [hw3];have hlt:M_of t0 < (P:ℤ)^2:=lt_of_not_ge (mf.mp (mf.mp (mf.mp u7).1).1).2;exact lt_of_le_of_lt (lml _ _) hlt
      have y0:Set.InjOn (fun t:ℕ × ℕ × ℕ=>t.2.2) F:=by
       intro t1 ht1 t2 ht2 heq;have hk1:=(mf.mp ht1).2;have hk2:=(mf.mp ht2).2;have hk:key t1=key t2:=hk1.trans hk2.symm;rcases t1 with ⟨a1,b1,c1⟩;rcases t2 with ⟨a2,b2,c2⟩;simp only [key,Prod.mk.injEq] at hk heq ⊢;exact ⟨hk.1,hk.2.1,heq⟩
      have hsub:F.image (fun t=>t.2.2) ⊆
        (Finset.Ico P (2*P)).filter (fun p3 =>
          Nat.Prime p3/\p3≠w.1/\((w.1:ℤ)^2∣w.2.2.1*(w.2.1:ℤ)^2*(p3:ℤ)^2-w.2.2.2)):=by
       intro p3 hp3;rcases mim.mp hp3 with ⟨t,htF,rfl⟩;rcases mf.mp htF with ⟨ht_lk,hkw⟩;have ht_pr:=(mf.mp (mf.mp (mf.mp (mf.mp ht_lk).1).1).1).1;have hfl:=mf.mp ht_pr
       have h1:t.1=w.1:=congrArg Prod.fst hkw;have h2:t.2.1=w.2.1:=congrArg (fun x=>x.2.1) hkw;have h3:(normOf t).1=w.2.2.1:=congrArg (fun x=>x.2.2.1) hkw;have h4:A_of t=w.2.2.2:=congrArg (fun x=>x.2.2.2) hkw
       refine mf.mpr ⟨(mpd.mp (mpd.mp hfl.1).2).2,hfl.2.2.2.1,by rw [← h1];exact hfl.2.2.2.2.2.1.symm,?_⟩;refine ⟨-((normOf t).2.1*(t.2.2:ℤ)^2+(normOf t).2.2*(t.2.1:ℤ)^2),?_⟩;rw [← h1,← h2,← h3,← h4];dsimp [A_of];ring
      calc
       F.card=(F.image (fun t=>t.2.2)).card:=(Finset.card_image_iff.mpr y0).symm
       _ <= _:=clc hsub
       _ <= 2:=R8 (by omega) o1 e4 e3 h12 q7 j2
     · change F.card<=2;rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty];omega
   have z0:(layer k).card=∑ w∈Kset,((layer k).filter (fun t=>key t=w)).card:=by
     rw [← card_biUnion]
     ·
      congr 1;ext t;simp only [mbu,mf];constructor
      · intro ht;exact ⟨key t,v0 t ht,ht,rfl⟩
      · rintro ⟨_,_,ht,_⟩;exact ht
     ·
      intro w1 _ w2 _ hne;dsimp only [Function.onFun];rw [djl];intro t h1 h2;exact hne ((mf.mp h1).2.symm.trans (mf.mp h2).2)
   have w5:(Kset.card:E)<=4*(P:E)^2*(Mmax:E)*(Amax:E):=by
     have v6:∀ m:ℕ,((Finset.Icc (-(m:ℤ)) (m:ℤ)).erase 0).card=2*m:=by
      intro m;rw [card_erase_of_mem (mfc.mpr ⟨by omega,by omega⟩),Int.card_Icc];omega
     have h1:Kset.card=P*(P*((2*Mmax)*(2*Amax))):=by
      simp only [Kset,card_product,Nat.card_Ico,v6];have h2P:2*P-P=P:=by omega
      rw [h2P]
     have h2:Kset.card=4*P^2*Mmax*Amax:=by rw [h1];ring
     exact_mod_cast h2.le
   have r8:((layer k).card:E)<=(Kset.card:E)*2:=by
     rw [z0,Nat.cast_sum]
     calc
      _ <= ∑ _w∈Kset,(2:E):=sls (fun w hw=>by exact_mod_cast o4 w hw)
      _ = _:=by simp
   calc
     ((layer k).card:E)<=8*(P:E)^2*(Mmax:E)*(Amax:E):=by linarith
     _ <= 8*(P:E)^2*(200*(N:E)*(H:E)/((P:E)^4*K))*(3200*(H:E)^2/K):=by gcongr
     _ = (5120000:E)*((N:E)*(H:E)^3/((P:E)^2*K^2)):=by field_simp [q0.ne',(by positivity:K≠0)];ring
     _ <= (2*10^7:E)*((N:E)*(H:E)^3/((P:E)^2*K^2)) :=mlr (by norm_num) (by positivity)
     _ = 2*10^7*(N:E)*(H:E)^3/((P:E)^2*K^2):=by ring
 have z3:∑ t∈R2_main,((T2 N H P D D' t).card:E) <= 10^7*(N:E)*(H:E)/(P:E)^(3/2:E):=by
  have e1:=M1 B_log (U:=(P:E)^3)
   (V:=4*10^11*(N:E)^2*(H:E)^2/(P:E)^6) (by positivity) (by positivity)
  have w3:∀ k∈rg B_log,2*(2:E)^k*((layer k).card:E) <= 2*min ((2:E)^k*(P:E)^3)
           (4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k):=by
   intro k _;have h1:(2:E)^k*((layer k).card:E)<=(2:E)^k*(P:E)^3 :=mll (w4 k) (by positivity)
   have h2:(2:E)^k*((layer k).card:E) <= 4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k:=by
     have h:=mll (u4 k) (by positivity:(0:E)<=(2:E)^k);have v5:(2:E)^k*(4*10^11*(N:E)^2*(H:E)^2/((P:E)^6*((2:E)^k)^2)) = 4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k:=by field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)]
     linarith
   linarith [le_min h1 h2]
  have e5:∑ t∈R2_main,((T2 N H P D D' t).card:E) <= 8*((P:E)^3*(4*10^11*(N:E)^2*(H:E)^2/(P:E)^6))^(1/2:E):=by
   calc
     _ <= ∑ k∈rg B_log,(2*(2:E)^k*((layer k).card:E)):=q9
     _ <= ∑ k∈rg B_log,(2*min ((2:E)^k*(P:E)^3)
        (4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k)):=sls w3
     _ = 2*∑ k∈rg B_log,min ((2:E)^k*(P:E)^3)
        (4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k):=(mul_sum _ _ _).symm
     _ <= 2*(4*((P:E)^3*(4*10^11*(N:E)^2*(H:E)^2/(P:E)^6))^(1/2:E)) :=mll e1 (by norm_num)
     _ = _:=by ring
  have u8:((P:E)^3*(4*10^11*(N:E)^2*(H:E)^2/(P:E)^6))^(1/2:E) <= 10^6*((N:E)*(H:E)/(P:E)^(3/2:E)):=by
   have v5:(P:E)^3*(4*10^11*(N:E)^2*(H:E)^2/(P:E)^6) = (4*10^11:E)*(((N:E)*(H:E))^2/(P:E)^3):=by field_simp [q0.ne']
   rw [v5,mul_rpow (by positivity) (by positivity),div_rpow (by positivity) (by positivity),← rpn ((N:E)*(H:E)) 2,← rpm (by positivity),← rpn (P:E) 3,← rpm q0.le];have v3:(2:E)*(1/2:E)=1:=by norm_num
   have v8:(3:E)*(1/2:E)=3/2:=by norm_num
   push_cast;rw [v3,rpow_one,v8]
   have hc:(4*10^11:E)^(1/2:E)<=10^6:=by
     have hle:(4*10^11:E)<=(10^6:E)^2:=by norm_num
     have hrp:=rpl (by positivity) hle (by norm_num:(0:E)<=1/2);rw [← rpn (10^6:E) 2,← rpm (by positivity)] at hrp;push_cast at hrp;rw [v3,rpow_one] at hrp;exact hrp
   exact mlr hc (by positivity)
  calc
   ∑ t∈R2_main,((T2 N H P D D' t).card:E)
      <= 8*(10^6*((N:E)*(H:E)/(P:E)^(3/2:E))) :=
     e5.trans (mll u8 (by norm_num))
   _ = (8*10^6:E)*((N:E)*(H:E)/(P:E)^(3/2:E)):=by ring
   _ <= (10^7:E)*((N:E)*(H:E)/(P:E)^(3/2:E)) :=mlr (by norm_num) (by positivity)
   _ = 10^7*(N:E)*(H:E)/(P:E)^(3/2:E):=by ring
 have z2:∑ t∈R2_main,((T2 N H P D D' t).card:E) <= 4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E):=by
  have e1:=M1 B_log (U:=(P:E)^3)
   (V:=2*10^7*(N:E)*(H:E)^3/(P:E)^2) (by positivity) (by positivity)
  have w3:∀ k∈rg B_log,2*(2:E)^k*((layer k).card:E) <= 2*min ((2:E)^k*(P:E)^3)
           (2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k):=by
   intro k _;have h1:(2:E)^k*((layer k).card:E)<=(2:E)^k*(P:E)^3 :=mll (w4 k) (by positivity)
   have h2:(2:E)^k*((layer k).card:E) <= 2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k:=by
     have h:=mll (u3 k) (by positivity:(0:E)<=(2:E)^k);have v5:(2:E)^k*(2*10^7*(N:E)*(H:E)^3/((P:E)^2*((2:E)^k)^2)) = 2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k:=by field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)]
     linarith
   linarith [le_min h1 h2]
  have e5:∑ t∈R2_main,((T2 N H P D D' t).card:E) <= 8*((P:E)^3*(2*10^7*(N:E)*(H:E)^3/(P:E)^2))^(1/2:E):=by
   calc
     _ <= ∑ k∈rg B_log,(2*(2:E)^k*((layer k).card:E)):=q9
     _ <= ∑ k∈rg B_log,(2*min ((2:E)^k*(P:E)^3)
        (2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k)):=sls w3
     _ = 2*∑ k∈rg B_log,min ((2:E)^k*(P:E)^3)
        (2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k):=(mul_sum _ _ _).symm
     _ <= 2*(4*((P:E)^3*(2*10^7*(N:E)*(H:E)^3/(P:E)^2))^(1/2:E)) :=mll e1 (by norm_num)
     _ = _:=by ring
  have u8:((P:E)^3*(2*10^7*(N:E)*(H:E)^3/(P:E)^2))^(1/2:E) <= 5000*((N:E)^(1/2:E)*((H:E)^(3/2:E)*(P:E)^(1/2:E))):=by
   have v5:(P:E)^3*(2*10^7*(N:E)*(H:E)^3/(P:E)^2) = (2*10^7:E)*((N:E)*((H:E)^3*(P:E))):=by field_simp [q0.ne']
   rw [v5,mul_rpow (by positivity) (by positivity),mul_rpow j5.le (by positivity),mul_rpow (by positivity) q0.le,← rpn (H:E) 3,← rpm o0.le];have v3:(2:E)*(1/2:E)=1:=by norm_num
   have v8:(3:E)*(1/2:E)=3/2:=by norm_num
   push_cast;rw [v8]
   have hc:(2*10^7:E)^(1/2:E)<=5000:=by
     have hle:(2*10^7:E)<=(5000:E)^2:=by norm_num
     have hrp:=rpl (by positivity) hle (by norm_num:(0:E)<=1/2);rw [← rpn (5000:E) 2,← rpm (by positivity)] at hrp;push_cast at hrp;rw [v3,rpow_one] at hrp;exact hrp
   exact mlr hc (by positivity)
  calc
   ∑ t∈R2_main,((T2 N H P D D' t).card:E)
      <= 8*(5000*((N:E)^(1/2:E)*((H:E)^(3/2:E)*(P:E)^(1/2:E)))) :=
     e5.trans (mll u8 (by norm_num))
   _ = 4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E):=by ring
 have k0:=le_min z3 z2;linarith
set_option maxHeartbeats 400000 in
lemma Q7 {N H P D D':ℕ} {t:ℕ × ℕ × ℕ}
  (hrk1:M0 (T2 N H P D D' t)) :
  ∃ r1 r2 r3 d0:ℕ,1<=r1/\1<=r2/\1<=r3 /\ (T2 N H P D D' t).card<=d0/\d0<=D /\ (d0*r1,d0*r2,d0*r3)∈T2 N H P D D' t:=by
 let Q:=T2 N H P D D' t;rcases hrk1 with ⟨⟨q0,hq0⟩,hno3,hno2⟩
 have v8:∀ a∈Q,∀ b∈Q,a.2.1*b.2.2=a.2.2*b.2.1/\a.2.2*b.1=a.1*b.2.2/\a.1*b.2.1=a.2.1*b.1:=by
  intro a ha b hb
  have v0:¬ ((T4 a).2.1*(T4 b).2.2-(T4 a).2.2*(T4 b).2.1≠0 \/ (T4 a).2.2*(T4 b).1-(T4 a).1*(T4 b).2.2≠0 \/ (T4 a).1*(T4 b).2.1-(T4 a).2.1*(T4 b).1≠0) := fun h=>hno2 ⟨hno3,a,ha,b,hb,h⟩
  push Not at v0
  dsimp [T4] at v0;exact ⟨by exact_mod_cast (sub_eq_zero.mp v0.1),by exact_mod_cast (sub_eq_zero.mp v0.2.1),by exact_mod_cast (sub_eq_zero.mp v0.2.2)⟩
 let g0:=Nat.gcd (Nat.gcd q0.1 q0.2.1) q0.2.2
 have u1:1<=q0.1/\1<=q0.2.1/\1<=q0.2.2:=by
  have w4:=mpd.mp (mf.mp hq0).1;have q9:=mpd.mp w4.2;exact ⟨(mfc.mp w4.1).1,(mfc.mp q9.1).1,(mfc.mp q9.2).1⟩
 have v3:0 < g0:=Nat.gcd_pos_of_pos_right _ (by omega);let r1:=q0.1/g0;let r2:=q0.2.1/g0;let r3:=q0.2.2/g0;have q8:g0*r1=q0.1:=Nat.mul_div_cancel' ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
 have w2:g0*r2=q0.2.1:=Nat.mul_div_cancel' ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _));have w1:g0*r3=q0.2.2:=Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
 have w7:1<=r1/\1<=r2/\1<=r3:=by
  refine ⟨?_,?_,?_⟩
  · by_contra h;push Not at h;have h0:r1=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at q8;omega
  · by_contra h;push Not at h;have h0:r2=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at w2;omega
  · by_contra h;push Not at h;have h0:r3=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at w1;omega
 have q4:∀ q∈Q,
   let d:=Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2
   q=(d*r1,d*r2,d*r3)/\1<=d/\d<=D:=by
  intro q hq
  have u2:1<=q.1/\1<=q.2.1/\1<=q.2.2:=by
   have w4:=mpd.mp (mf.mp hq).1;have q9:=mpd.mp w4.2;exact ⟨(mfc.mp w4.1).1,(mfc.mp q9.1).1,(mfc.mp q9.2).1⟩
  set d:=Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2;have v7:1<=d:=Nat.gcd_pos_of_pos_right _ (by omega);have v9:d<=D:=(mf.mp hq).2.2.2.2.2.2.2.2.2.2.1;have hp:=v8 q0 hq0 q hq;let s1:=q.1/d;let s2:=q.2.1/d;let s3:=q.2.2/d
  have q7:d*s1=q.1:=Nat.mul_div_cancel' ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _));have w0:d*s2=q.2.1:=Nat.mul_div_cancel' ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have q6:d*s3=q.2.2:=Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have v2:Nat.gcd (Nat.gcd r1 r2) r3=1:=by
   set k:=Nat.gcd (Nat.gcd r1 r2) r3;have hk1:g0*k∣q0.1:=q8 ▸ mul_dvd_mul_left g0 ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _));have hk2:g0*k∣q0.2.1:=w2 ▸ mul_dvd_mul_left g0 ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
   have hk3:g0*k∣q0.2.2:=w1 ▸ mul_dvd_mul_left g0 (Nat.gcd_dvd_right _ _);have hkg:g0*k∣g0:=Nat.dvd_gcd (Nat.dvd_gcd hk1 hk2) hk3;have hle:g0*k<=g0:=Nat.le_of_dvd v3 hkg;have v6:0 < k:=Nat.gcd_pos_of_pos_right _ (by omega);nlinarith
  have v1:Nat.gcd (Nat.gcd s1 s2) s3=1:=by
   set k:=Nat.gcd (Nat.gcd s1 s2) s3;have hk1:d*k∣q.1:=q7 ▸ mul_dvd_mul_left d ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _));have hk2:d*k∣q.2.1:=w0 ▸ mul_dvd_mul_left d ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
   have hk3:d*k∣q.2.2:=q6 ▸ mul_dvd_mul_left d (Nat.gcd_dvd_right _ _);have hkd:d*k∣d:=Nat.dvd_gcd (Nat.dvd_gcd hk1 hk2) hk3;have hle:d*k<=d:=Nat.le_of_dvd (by omega) hkd
   have u0:1<=s3:=by
    by_contra h;push Not at h
    have hs0:s3=0:=Nat.lt_one_iff.mp h;rw [hs0,mul_zero] at q6;omega
   have v6:0 < k:=Nat.gcd_pos_of_pos_right _ (by omega);nlinarith
  have v5:r1*s2=r2*s1:=by
   have:(g0*d)*(r1*s2)=(g0*d)*(r2*s1):=by
    calc
     (g0*d)*(r1*s2)=(g0*r1)*(d*s2):=by ring
     _ = q0.1*q.2.1:=by rw [q8,w0]
     _ = q0.2.1*q.1:=hp.2.2
     _ = (g0*r2)*(d*s1):=by rw [w2,q7]
     _ = (g0*d)*(r2*s1):=by ring
   exact mul_left_cancel₀ (by positivity) this
  have v4:r1*s3=r3*s1:=by
   have:(g0*d)*(r1*s3)=(g0*d)*(r3*s1):=by
    calc
     (g0*d)*(r1*s3)=(g0*r1)*(d*s3):=by ring
     _ = q0.1*q.2.2:=by rw [q8,q6]
     _ = q0.2.2*q.1:=hp.2.1.symm
     _ = (g0*r3)*(d*s1):=by rw [w1,q7]
     _ = (g0*d)*(r3*s1):=by ring
   exact mul_left_cancel₀ (by positivity) this
  have q5:r1=s1:=by
   have h1:Nat.gcd (Nat.gcd (r1*s1) (r1*s2)) (r1*s3)=r1:=by rw [Nat.gcd_mul_left,Nat.gcd_mul_left,v1,mul_one]
   have h2:Nat.gcd (Nat.gcd (s1*r1) (s1*r2)) (s1*r3)=s1:=by rw [Nat.gcd_mul_left,Nat.gcd_mul_left,v2,mul_one]
   calc
    r1=Nat.gcd (Nat.gcd (r1*s1) (r1*s2)) (r1*s3):=h1.symm
    _ = Nat.gcd (Nat.gcd (s1*r1) (s1*r2)) (s1*r3):=by rw [mul_comm r1 s1,v5,v4,mul_comm r2 s1,mul_comm r3 s1]
    _ = s1:=h2
  have w9:r2=s2:=by
   have:r1*s2=r1*r2:=by rw [v5,← q5,mul_comm]
   exact (mul_left_cancel₀ (by omega) this).symm
  have w8:r3=s3:=by
   have:r1*s3=r1*r3:=by rw [v4,← q5,mul_comm]
   exact (mul_left_cancel₀ (by omega) this).symm
  refine ⟨?_,v7,v9⟩;rcases q with ⟨q1,q2,q3⟩;simp only [Prod.mk.injEq];exact ⟨by rw [q5,q7],by rw [w9,w0],by rw [w8,q6]⟩
 let dSet:=Q.image (fun q=>Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2);have w5:dSet.Nonempty:=⟨_,Finset.mem_image_of_mem _ hq0⟩;let d0:=dSet.max' w5;rcases mim.mp (Finset.max'_mem dSet w5) with ⟨qm,hqm,hd0_eq⟩
 have hd0_eq':Nat.gcd (Nat.gcd qm.1 qm.2.1) qm.2.2=d0:=hd0_eq;have w3:=q4 qm hqm
 have w6:Q.card<=d0:=by
  have u3:Set.InjOn (fun q:ℕ × ℕ × ℕ=>Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2) Q:=by
   intro a ha b hb heq;dsimp only at heq;rw [(q4 a ha).1,(q4 b hb).1,heq]
  have hsub:dSet⊆Finset.Icc 1 d0:=by
   intro d hd;rcases mim.mp hd with ⟨q,hq,rfl⟩;exact mfc.mpr ⟨(q4 q hq).2.1,le_max' dSet _ hd⟩
  calc
   Q.card=dSet.card:=(Finset.card_image_iff.mpr u3).symm
   _ <= (Finset.Icc 1 d0).card:=clc hsub
   _ = d0:=by rw [Nat.card_Icc];omega
 refine ⟨r1,r2,r3,d0,w7.1,w7.2.1,w7.2.2,w6,hd0_eq' ▸ w3.2.2,?_⟩;rw [← hd0_eq',← w3.1];exact hqm
set_option maxHeartbeats 2000000 in
lemma B0 {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:4<=P)
  (hHP:H<=4*P) (hD:1<=D) (hDH:D<=H) (hD':1<=D') :
  (∑ t∈(T6 P).filter (fun t=>M0 (T2 N H P D D' t)),((T2 N H P D D' t).card:E)) <= 300*(N:E)^(3/5:E)*(H:E)^(6/5:E) + 800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E) + 2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by
 classical
 let R1:=(T6 P).filter (fun t=>M0 (T2 N H P D D' t));have q0:(0:E) < (P:E):=by exact_mod_cast (show 0 < P by omega)
 have z4:(0:E) < (N:E):=by exact_mod_cast hN
 have v0:(0:E) < (H:E):=by exact_mod_cast hH
 have r6:(0:E) < (D':E):=by exact_mod_cast hD'
 let B1:ℕ:=Nat.log 2 D+2
 let T1:ℕ->Finset (ℕ × ℕ × ℕ):=fun k =>
  R1.filter (fun t=>2^k<=(T2 N H P D D' t).card /\ (T2 N H P D D' t).card < 2^(k+1))
 have c4:∑ t∈R1,((T2 N H P D D' t).card:E) <= ∑ k∈rg B1,(2*(2:E)^k*((T1 k).card:E)):=by
  have b8:R1=(rg B1).biUnion T1:=by
   ext t;simp only [mbu,mrg,T1,mf];constructor
   ·
    intro ht;have f2:=(mf.mp ht).2;obtain ⟨_,_,_,d0,_,_,_,hcd0,hd0D,_⟩:=Q7 f2;have u9:1<=(T2 N H P D D' t).card:=card_pos.mpr f2.1;have l2:(T2 N H P D D' t).card<=D:=hcd0.trans hd0D
    let k:=Nat.log 2 (T2 N H P D D' t).card;refine ⟨k,?_,ht,Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by norm_num) _⟩
    have:=Nat.log_mono_right (b:=2) l2;dsimp [B1];omega
   · rintro ⟨_,_,ht,_,_⟩;exact ht
  have v8:Set.PairwiseDisjoint (↑(rg B1):Set ℕ) T1:=by
   intro k1 _ k2 _ hne;dsimp only [Function.onFun];rw [djl];intro t ht1 ht2;have h1:=(mf.mp ht1).2;have h2:=(mf.mp ht2).2;rcases lt_or_gt_of_ne hne with hlt | hgt
   · have:2^(k1+1)<=2^k2:=Nat.pow_le_pow_right (by norm_num) (by omega);omega
   · have:2^(k2+1)<=2^k1:=Nat.pow_le_pow_right (by norm_num) (by omega);omega
  rw [b8,sum_biUnion v8];apply sls;intro k _
  calc
   ∑ t∈T1 k,((T2 N H P D D' t).card:E)
      <= ∑ _t∈T1 k,(2*(2:E)^k):=by
    apply sls;intro t ht
    have:((T2 N H P D D' t).card:E)<=(2:E)^(k+1):=by exact_mod_cast (mf.mp ht).2.2.le
    rw [pow_succ'] at this;linarith
   _ = 2*(2:E)^k*((T1 k).card:E):=by simp;ring
 let PrimePairs:Finset (ℕ × ℕ) := ((Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P))).filter (fun p =>
   Nat.Prime p.1/\Nat.Prime p.2/\p.1≠p.2)
 have u3:(PrimePairs.card:E)<=(P:E)^2:=by
  have h1:PrimePairs.card<=((Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P))).card :=card_filter_le _ _;simp only [card_product,Nat.card_Ico] at h1;have h2P:2*P-P=P:=by omega
  rw [h2P] at h1
  have:(PrimePairs.card:E)<=(P:E)*(P:E):=by exact_mod_cast h1
  linarith
 let pairFiber:ℕ->(ℕ × ℕ)->Finset (ℕ × ℕ):=fun k p =>
  let K:=2^k;let Rmax:=2*N/(K*P^2)
  ((Finset.Icc 1 Rmax)×ˢ(Finset.Icc 1 Rmax)).filter (fun r =>
   K*(p.1^2*r.1)<=2*N/\K*(p.2^2*r.2)<=2*N /\
   1 <= |((p.1:ℤ)^2*(r.1:ℤ)-(p.2:ℤ)^2*(r.2:ℤ))| /\
   (K:ℤ) * |((p.1:ℤ)^2*(r.1:ℤ)-(p.2:ℤ)^2*(r.2:ℤ))| < (H:ℤ) /\
   Nat.gcd r.1 r.2<=D')
 let pairRank2:ℕ->(ℕ × ℕ)->Prop:=fun k p =>
  ∃ u∈pairFiber k p,∃ v∈pairFiber k p,(u.1:ℤ)*(v.2:ℤ)-(u.2:ℤ)*(v.1:ℤ)≠0
 have o1:∀ k∈rg B1,2*(2:E)^k*((T1 k).card:E) <= 2*min ((2:E)^k*(P:E)^3)
           (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)) +
    6*(H:E)*(∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E)):=by
  intro k _
  by_cases hne:(T1 k).Nonempty
  ·
   have k9:2^k<=H:=by
    rcases hne with ⟨t0,ht0⟩;rcases mf.mp ht0 with ⟨ht0_R1,hge,_⟩;obtain ⟨_,_,_,d0,_,_,_,hcd0,hd0D,_⟩:=Q7 (mf.mp ht0_R1).2;omega
   let K:=2^k;have q3:(0:E) < (K:E):=by positivity
   have v6:∀ t∈T1 k,∃ r:ℕ × ℕ × ℕ,(r.1,r.2.1)∈pairFiber k (t.1,t.2.1) /\ (K:ℤ) * |((t.1:ℤ)^2*(r.1:ℤ)-(t.2.2:ℤ)^2*(r.2.2:ℤ))| < (H:ℤ) /\ D8 P t.2.2 (t.2.2^2*r.2.2):=by
    intro t ht;rcases mf.mp ht with ⟨ht_R1,hge,_⟩;have v2:=(mf.mp ht_R1).1;have z2:=mf.mp v2;obtain ⟨r1,r2,r3,d0,hr1,hr2,hr3,hcd0,_,hmem⟩ :=Q7 (mf.mp ht_R1).2;have q7:K<=d0:=hge.trans hcd0
    have hfl:=(mf.mp hmem).2;have z1:P<=t.1:=(mfo.mp (mpd.mp z2.1).1).1;have z0:P<=t.2.1:=(mfo.mp (mpd.mp (mpd.mp z2.1).2).1).1
    have j3:K*(t.1^2*r1)<=2*N:=by
      calc
        K*(t.1^2*r1)<=d0*(t.1^2*r1):=Nat.mul_le_mul_right _ q7
        _ = t.1^2*(d0*r1):=by ring
        _ <= 2*N:=hfl.1
    have y2:K*(t.2.1^2*r2)<=2*N:=by
      calc
        K*(t.2.1^2*r2)<=d0*(t.2.1^2*r2):=Nat.mul_le_mul_right _ q7
        _ = t.2.1^2*(d0*r2):=by ring
        _ <= 2*N:=hfl.2.1
    have y5:r1<=2*N/(K*P^2):=by
      apply Nat.le_div_iff_mul_le (by positivity) |>.mpr
      calc
        r1*(K*P^2)=K*(P^2*r1):=by ring
        _ <= K*(t.1^2*r1):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left z1 2))
        _ <= 2*N:=j3
    have y4:r2<=2*N/(K*P^2):=by
      apply Nat.le_div_iff_mul_le (by positivity) |>.mpr
      calc
        r2*(K*P^2)=K*(P^2*r2):=by ring
        _ <= K*(t.2.1^2*r2):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left z0 2))
        _ <= 2*N:=y2
    have d2:(t.1:ℤ)^2*(r1:ℤ)-(t.2.1:ℤ)^2*(r2:ℤ)≠0:=by
      intro h0
      have k7:t.1^2*(d0*r1)=t.2.1^2*(d0*r2):=by
        have:(t.1:ℤ)^2*((d0:ℤ)*(r1:ℤ))=(t.2.1:ℤ)^2*((d0:ℤ)*(r2:ℤ)):=by linear_combination (d0:ℤ)*h0
        exact_mod_cast this
      have y0:=hfl.2.2.2.2.2.2.1;have f4:=hfl.2.2.2.2.2.2.2.1;rw [k7] at y0;exact z2.2.2.2.2.1 (G2 y0 f4)
    have d3:(K:ℤ) * |((t.1:ℤ)^2*(r1:ℤ)-(t.2.1:ℤ)^2*(r2:ℤ))| < (H:ℤ):=by
      have h:=hfl.2.2.2.2.2.1;have v4:(t.1:ℤ)^2*((d0*r1:ℕ):ℤ)-(t.2.1:ℤ)^2*((d0*r2:ℕ):ℤ) = (d0:ℤ)*((t.1:ℤ)^2*(r1:ℤ)-(t.2.1:ℤ)^2*(r2:ℤ)):=by push_cast;ring
      rw [v4,abs_mul,aon (ncn d0)] at h;have hKd:(K:ℤ)<=(d0:ℤ):=by exact_mod_cast q7
      nlinarith [abs_nonneg ((t.1:ℤ)^2*(r1:ℤ)-(t.2.1:ℤ)^2*(r2:ℤ))]
    have d1:(K:ℤ) * |((t.1:ℤ)^2*(r1:ℤ)-(t.2.2:ℤ)^2*(r3:ℤ))| < (H:ℤ):=by
      have h:=hfl.2.2.2.1;have v4:(t.1:ℤ)^2*((d0*r1:ℕ):ℤ)-(t.2.2:ℤ)^2*((d0*r3:ℕ):ℤ) = (d0:ℤ)*((t.1:ℤ)^2*(r1:ℤ)-(t.2.2:ℤ)^2*(r3:ℤ)):=by push_cast;ring
      rw [v4,abs_mul,aon (ncn d0)] at h;have hKd:(K:ℤ)<=(d0:ℤ):=by exact_mod_cast q7
      nlinarith [abs_nonneg ((t.1:ℤ)^2*(r1:ℤ)-(t.2.2:ℤ)^2*(r3:ℤ))]
    have b5:Nat.gcd r1 r2<=D':=by
      have h:=hfl.2.2.2.2.2.2.2.2.2.2;rw [Nat.gcd_mul_left] at h;have g5:1<=d0:=by omega
      nlinarith
    refine ⟨(r1,r2,r3),?_,d1,K6 hfl.2.2.2.2.2.2.2.2.1⟩;simp only [pairFiber,mf,mpd,mfc];exact ⟨⟨⟨hr1,y5⟩,⟨hr2,y4⟩⟩,j3,y2,Int.one_le_abs d2,d3,b5⟩
   let rOf:(ℕ × ℕ × ℕ)->ℕ × ℕ × ℕ:=fun t=>if h:t∈T1 k then Classical.choose (v6 t h) else (0,0,0)
   have q1:∀ t∈T1 k,((rOf t).1,(rOf t).2.1)∈pairFiber k (t.1,t.2.1) /\ (K:ℤ) * |((t.1:ℤ)^2*((rOf t).1:ℤ)-(t.2.2:ℤ)^2*((rOf t).2.2:ℤ))| < (H:ℤ) /\ D8 P t.2.2 (t.2.2^2*(rOf t).2.2):=by
    intro t ht;simp only [rOf,ht,↓reduceDIte];exact Classical.choose_spec (v6 t ht)
   let T1_rk2:=(T1 k).filter (fun t=>pairRank2 k (t.1,t.2.1));let T1_rk1:=(T1 k).filter (fun t=>¬ pairRank2 k (t.1,t.2.1));have o0:(T1 k).card=T1_rk2.card+T1_rk1.card :=(Finset.card_filter_add_card_filter_not _).symm
   have r9:∀ (U:Finset (ℕ × ℕ × ℕ)) (PP_sub:Finset (ℕ × ℕ)),U⊆T1 k->(∀ t∈U,(t.1,t.2.1)∈PP_sub) -> (U.card:E)<=(3*(H:E)/(K:E))*∑ p∈PP_sub,((pairFiber k p).card:E):=by
    intro U PP_sub hU_sub hU_pp;let proj:(ℕ × ℕ × ℕ)->(ℕ × ℕ) × (ℕ × ℕ):=fun t=>((t.1,t.2.1),((rOf t).1,(rOf t).2.1));let target:Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=PP_sub.biUnion (fun p=>(pairFiber k p).image (fun r=>(p,r)))
    have z8:∀ t∈U,proj t∈target:=by
      intro t ht;refine mbu.mpr ⟨(t.1,t.2.1),hU_pp t ht,?_⟩;exact Finset.mem_image_of_mem _ (q1 t (hU_sub ht)).1
    have z9:∀ w∈target,((U.filter (fun t=>proj t=w)).card:E)<=3*(H:E)/(K:E):=by
      intro w _;let F:=U.filter (fun t=>proj t=w);let mOf:(ℕ × ℕ × ℕ)->ℤ:=fun t=>((t.2.2^2*(rOf t).2.2:ℕ):ℤ)
      have b0:Set.InjOn mOf F:=by
        intro t1 ht1 t2 ht2 heq;have h1:=mf.mp ht1;have h2:=mf.mp ht2;have l1:t1.2.2^2*(rOf t1).2.2=t2.2.2^2*(rOf t2).2.2:=by dsimp [mOf] at heq;exact_mod_cast heq
        have hm1:=(q1 t1 (hU_sub h1.1)).2.2;have hm2:=(q1 t2 (hU_sub h2.1)).2.2;rw [l1] at hm1;have o8:t1.2.2=t2.2.2:=G2 hm1 hm2;have y6:proj t1=proj t2:=h1.2.trans h2.2.symm
        rcases t1 with ⟨a1,b1,c1⟩;rcases t2 with ⟨a2,b2,c2⟩;simp only [proj,Prod.mk.injEq] at y6 o8 ⊢;exact ⟨y6.1.1,y6.1.2,o8⟩
      let center:ℤ:=(w.1.1:ℤ)^2*(w.2.1:ℤ);let rad:ℤ:=(H/K:ℕ)
      have y9:F.image mOf⊆Finset.Icc (center-rad) (center+rad):=by
        intro m hm;rcases mim.mp hm with ⟨t,htF,rfl⟩;have hfl:=mf.mp htF;have hlt:=(q1 t (hU_sub hfl.1)).2.1;have hp1:t.1=w.1.1:=congrArg (fun x=>x.1.1) hfl.2;have hr1:(rOf t).1=w.2.1:=congrArg (fun x=>x.2.1) hfl.2
        rw [hp1,hr1] at hlt
        have k8:|(center-mOf t)| <= rad:=by
          have h1:(K:ℤ) * |center-mOf t| < (H:ℤ):=by dsimp [center,mOf];exact hlt
          have l4:|center-mOf t| <= (H:ℤ)/(K:ℤ) :=Int.le_ediv_of_mul_le (by exact_mod_cast (show 0 < K by positivity)) (by linarith);dsimp [rad];exact_mod_cast l4
        have hbd:=abs_le.mp k8;exact mfc.mpr ⟨by omega,by omega⟩
      have hcard:F.card<=2*(H/K)+1:=by
        calc
          F.card=(F.image mOf).card:=(Finset.card_image_iff.mpr b0).symm
          _ <= (Finset.Icc (center-rad) (center+rad)).card:=clc y9
          _ = 2*(H/K)+1:=by rw [Int.card_Icc];dsimp [rad];omega
      have g4:((H/K:ℕ):E)<=(H:E)/(K:E):=by rw [le_div_iff₀ q3];exact_mod_cast Nat.div_mul_le_self H K
      have j3:(1:E)<=(H:E)/(K:E):=(one_le_div q3).mpr (by exact_mod_cast k9);have m0:(F.card:E)<=2*((H/K:ℕ):E)+1:=by exact_mod_cast hcard
      change (F.card:E)<=3*(H:E)/(K:E);have h3:3*(H:E)/(K:E)=3*((H:E)/(K:E)):=by ring
      linarith
    have o7:U.card=∑ w∈target,(U.filter (fun t=>proj t=w)).card:=by
      rw [← card_biUnion]
      ·
        congr 1;ext t;simp only [mbu,mf];constructor
        · intro ht;exact ⟨proj t,z8 t ht,ht,rfl⟩
        · rintro ⟨_,_,ht,_⟩;exact ht
      ·
        intro w1 _ w2 _ hne;dsimp only [Function.onFun];rw [djl];intro t h1 h2;exact hne ((mf.mp h1).2.symm.trans (mf.mp h2).2)
    have w7:(target.card:E)<=∑ p∈PP_sub,((pairFiber k p).card:E):=by
      have h1:target.card<=∑ p∈PP_sub,((pairFiber k p).image (fun r=>(p,r))).card :=card_biUnion_le
      have h2:∑ p∈PP_sub,((pairFiber k p).image (fun r=>(p,r))).card = ∑ p∈PP_sub,(pairFiber k p).card:=by
        apply sum_congr rfl;intro p _;exact cii _ (fun a b h=>(Prod.mk.inj h).2)
      exact_mod_cast (h2 ▸ h1)
    rw [o7,Nat.cast_sum]
    calc
      _ <= ∑ _w∈target,(3*(H:E)/(K:E)):=sls z9
      _ = (3*(H:E)/(K:E))*(target.card:E):=by simp;ring
      _ <= (3*(H:E)/(K:E))*∑ p∈PP_sub,((pairFiber k p).card:E) :=mll w7 (by positivity)
   have w9:(T1_rk2.card:E)<=(P:E)^3:=by
    have y8:T1_rk2.card<=(T6 P).card :=((card_filter_le _ _).trans (card_filter_le _ _)).trans (card_filter_le _ _);exact (by exact_mod_cast y8:(T1_rk2.card:E)<=((T6 P).card:E)).trans (L6 P)
   have q8:(T1_rk2.card:E)<=600*(N:E)*(H:E)^2/((K:E)^3*(P:E)^2):=by
    let PP2:=PrimePairs.filter (fun p=>pairRank2 k p)
    have h1:=r9 T1_rk2 PP2 (filter_subset _ _) (by
      intro t ht;rcases mf.mp ht with ⟨ht_T1,hrk2⟩;have v2:=(mf.mp (mf.mp ht_T1).1).1;have hfl:=mf.mp v2;have hp:=mpd.mp hfl.1;have hp2:=mpd.mp hp.2
      exact mf.mpr ⟨mf.mpr ⟨mpd.mpr ⟨hp.1,hp2.1⟩,hfl.2.1,hfl.2.2.1,hfl.2.2.2.2.1⟩,hrk2⟩)
    have f7:∀ p∈PP2,((pairFiber k p).card:E)<=200*(N:E)*(H:E)/((K:E)^2*(P:E)^4):=by
      intro p hp;rcases mf.mp hp with ⟨hp_PP,u,hu,v,hv,hdet2⟩;have y1:=mf.mp hp_PP;have z1:P<=p.1:=(mfo.mp (mpd.mp y1.1).1).1;have z0:P<=p.2:=(mfo.mp (mpd.mp y1.1).2).1
      let S2:Finset (ℤ × ℤ):=(pairFiber k p).image (fun r=>((r.1:ℤ),(r.2:ℤ)))
      have f5:Function.Injective (fun r:ℕ × ℕ=>((r.1:ℤ),(r.2:ℤ))):=by
        intro a b h;simp only [Prod.mk.injEq,Nat.cast_inj] at h;ext <;> [exact h.1;exact h.2]
      have b9:((pairFiber k p).card:E)=(S2.card:E):=by exact_mod_cast (cii _ f5).symm
      have c0:∀ z∈S2,
          |((p.1:E)^2)*(z.1:E)| <= 2*(N:E)/(K:E) /\
          |((p.1:E)^2)*(z.1:E)-((p.2:E)^2)*(z.2:E)| <= (H:E)/(K:E):=by
        intro z hz;rcases mim.mp hz with ⟨r,hr,rfl⟩;have hfl:=(mf.mp hr).2;refine ⟨?_,?_⟩
        ·
          dsimp only;rw [aon (by positivity),le_div_iff₀ q3]
          have:(K:E)*((p.1:E)^2*(r.1:E))<=2*(N:E):=by exact_mod_cast hfl.1
          push_cast;linarith
        ·
          dsimp only;rw [le_div_iff₀ q3]
          have:(K:E) * |((p.1:E)^2*(r.1:E)-(p.2:E)^2*(r.2:E))| <= (H:E):=by exact_mod_cast hfl.2.2.2.1.le
          push_cast;linarith
      have f9:=B9 (p1:=(p.1:E)^2) (p2:=(p.2:E)^2)
        (A:=2*(N:E)/(K:E)) (B:=(H:E)/(K:E))
        (pow_pos (by exact_mod_cast (show 0 < p.1 by omega)) 2)
        (pow_pos (by exact_mod_cast (show 0 < p.2 by omega)) 2)
        (by positivity) (by positivity) S2 c0
        ⟨((u.1:ℤ),(u.2:ℤ)),Finset.mem_image_of_mem _ hu,((v.1:ℤ),(v.2:ℤ)),Finset.mem_image_of_mem _ hv,hdet2⟩
      rw [b9]
      have e9:(P:E)^4<=(p.1:E)^2*(p.2:E)^2:=by
        calc
          (P:E)^4=(P:E)^2*(P:E)^2:=by ring
          _ <= (p.1:E)^2*(p.2:E)^2 := mul_le_mul (pow_le_pow_left₀ q0.le (by exact_mod_cast z1) 2)
            (pow_le_pow_left₀ q0.le (by exact_mod_cast z0) 2) (by positivity) (by positivity)
      calc
        (S2.card:E)<=100*(2*(N:E)/(K:E))*((H:E)/(K:E))/((p.1:E)^2*(p.2:E)^2):=f9
        _ = (200*(N:E)*(H:E)/(K:E)^2)/((p.1:E)^2*(p.2:E)^2):=by ring
        _ <= (200*(N:E)*(H:E)/(K:E)^2)/(P:E)^4 :=dll (by positivity) (pow_pos q0 4) e9
        _ = 200*(N:E)*(H:E)/((K:E)^2*(P:E)^4):=by ring
    have f0:∑ p∈PP2,((pairFiber k p).card:E)<=200*(N:E)*(H:E)/((K:E)^2*(P:E)^2):=by
      calc
        _ <= ∑ _p∈PP2,(200*(N:E)*(H:E)/((K:E)^2*(P:E)^4)):=sls f7
        _ = (PP2.card:E)*(200*(N:E)*(H:E)/((K:E)^2*(P:E)^4)):=by simp
        _ <= (P:E)^2*(200*(N:E)*(H:E)/((K:E)^2*(P:E)^4)):=by
          have hle:(PP2.card:E)<=(PrimePairs.card:E):=by exact_mod_cast card_filter_le _ _
          exact mlr (hle.trans u3) (by positivity)
        _ = 200*(N:E)*(H:E)/((K:E)^2*(P:E)^2):=by field_simp [q0.ne']
    calc
      (T1_rk2.card:E)<=(3*(H:E)/(K:E))*(200*(N:E)*(H:E)/((K:E)^2*(P:E)^2)) :=h1.trans (mll f0 (by positivity))
      _ = 600*(N:E)*(H:E)^2/((K:E)^3*(P:E)^2):=by ring
   let PP1:=PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p)
   have z6:(T1_rk1.card:E)<=(3*(H:E)/(K:E))*∑ p∈PP1,((pairFiber k p).card:E) := r9 T1_rk1 PP1 (filter_subset _ _) (by
      intro t ht;rcases mf.mp ht with ⟨ht_T1,hnot2⟩;have v2:=(mf.mp (mf.mp ht_T1).1).1;have hfl:=mf.mp v2;have hp:=mpd.mp hfl.1;have hp2:=mpd.mp hp.2
      exact mf.mpr ⟨mf.mpr ⟨mpd.mpr ⟨hp.1,hp2.1⟩,hfl.2.1,hfl.2.2.1,hfl.2.2.2.2.1⟩,⟨_,(q1 t ht_T1).1⟩,hnot2⟩)
   have z7:(K:E)=(2:E)^k:=by dsimp [K];push_cast;rfl
   have g7:2*(2:E)^k*(T1_rk2.card:E) <= 2*min ((2:E)^k*(P:E)^3)
            (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)):=by
    have h1:(2:E)^k*(T1_rk2.card:E)<=(2:E)^k*(P:E)^3 :=mll w9 (by positivity)
    have h2:(2:E)^k*(T1_rk2.card:E) <= 600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2):=by
      rw [z7] at q8;have h:=mll q8 (by positivity:(0:E)<=(2:E)^k)
      have v4:(2:E)^k*(600*(N:E)*(H:E)^2/(((2:E)^k)^3*(P:E)^2)) = 600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2):=by field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)]
      linarith
    linarith [le_min h1 h2]
   have r7:2*(2:E)^k*(T1_rk1.card:E) <= 6*(H:E)*∑ p∈PP1,((pairFiber k p).card:E):=by
    rw [z7] at z6;have h:=mll z6 (by positivity:(0:E)<=2*(2:E)^k)
    have v4:2*(2:E)^k*(3*(H:E)/(2:E)^k*∑ p∈PP1,((pairFiber k p).card:E)) = 6*(H:E)*∑ p∈PP1,((pairFiber k p).card:E):=by
      generalize ∑ p∈PP1,((pairFiber k p).card:E)=S
      field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)];ring
    linarith
   have j7:((T1 k).card:E)=(T1_rk2.card:E)+(T1_rk1.card:E):=by exact_mod_cast o0
   dsimp only [PP1] at r7;rw [j7];linarith
  ·
   rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty,Nat.cast_zero,mul_zero]
   have k0:0<=min ((2:E)^k*(P:E)^3)
      (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)) :=
    le_min (by positivity) (by positivity)
   have j4:0<=∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E):=Finset.sum_nonneg (fun _ _=>ncn _);exact add_nonneg (mul_nonneg (by norm_num) k0) (mul_nonneg (by positivity) j4)
 have m5:∑ k∈rg B1,2*min ((2:E)^k*(P:E)^3)
          (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)) <=
   300*(N:E)^(3/5:E)*(H:E)^(6/5:E):=by
  have d8:∀ k∈rg B1,2*min ((2:E)^k*(P:E)^3)
           (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)) <=
      2*(600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(4/5:E)):=by
   intro k _
   have hm:=R4 (A:=(2:E)^k*(P:E)^3)
    (B:=600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2))
    (θ:=2/5) (by positivity) (by positivity) (by norm_num) (by norm_num)
   have q2:(0:E) < (2:E)^k:=by positivity
   have c8:((2:E)^k*(P:E)^3)^(2/5:E) = ((2:E)^k)^(2/5:E)*(P:E)^(6/5:E):=by
    rw [mul_rpow q2.le (by positivity),← rpn (P:E) 3,← rpm q0.le];norm_num
   have c6:(600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2))^(1-2/5:E) = (600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(6/5:E))*(P:E)^(-(6/5:E)):=by
    norm_num
    rw [div_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),mul_rpow (by norm_num) z4.le,mul_rpow (by positivity) (by positivity),← rpn (H:E) 2,← rpm v0.le,← rpn ((2:E)^k) 2,← rpm q2.le,← rpn (P:E) 2,← rpm q0.le]
    norm_num;rw [div_eq_mul_inv,mul_inv,← rpow_neg q2.le,← rpow_neg q0.le];ring
   rw [c8,c6] at hm;have o2:(P:E)^(6/5:E)*(P:E)^(-(6/5:E))=1:=by rw [← rpa q0];simp
   have r4:((2:E)^k)^(2/5:E)*((2:E)^k)^(-(6/5:E)) = ((2:E)^k)^(-(4/5:E)):=by rw [← rpa q2];norm_num
   have o5:((2:E)^k)^(2/5:E)*(P:E)^(6/5:E) * ((600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(6/5:E))*(P:E)^(-(6/5:E))) = (600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(4/5:E)):=by
    calc
      _ = (600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * (((2:E)^k)^(2/5:E)*((2:E)^k)^(-(6/5:E))) * ((P:E)^(6/5:E)*(P:E)^(-(6/5:E))):=by ring
      _ = _:=by rw [r4,o2,mul_one]
   rw [o5] at hm;linarith
  have f6:=P0 B1 (α:=4/5) (by norm_num)
  have e6:1/(1-(2:E)^(-(4/5:E)))<=3:=by
   have h2:(2:E)^(-(4/5:E))<=2/3:=by
    rw [rpow_neg (by norm_num)]
    have hle:(3/2:E)<=(2:E)^(4/5:E):=by
      have h5:(3/2:E)^5<=(2:E)^4:=by norm_num
      have hrp:=rpl (by positivity) h5 (by norm_num:(0:E)<=1/5);rw [← rpn (3/2:E) 5,← rpm (by norm_num),← rpn (2:E) 4,← rpm (by norm_num)] at hrp;norm_num at hrp;exact hrp
    have v5:=inv_anti₀ (by norm_num:(0:E) < 3/2) hle;norm_num at v5;exact v5
   have u9:0 < 1-(2:E)^(-(4/5:E)):=by linarith
   rw [div_le_iff₀ u9];linarith
  have m8:(600:E)^(3/5:E)<=50:=by
   have hle:(600:E)^3<=(50:E)^5:=by norm_num
   have hrp:=rpl (by positivity) hle (by norm_num:(0:E)<=1/5);rw [← rpn (600:E) 3,← rpm (by norm_num),← rpn (50:E) 5,← rpm (by norm_num)] at hrp;norm_num at hrp;exact hrp
  calc
   _ <= ∑ k∈rg B1,(2*(600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(4/5:E))):=sls d8
   _ = (2*(600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E)) * ∑ k∈rg B1,((2:E)^k)^(-(4/5:E)):=(mul_sum _ _ _).symm
   _ <= (2*50*(N:E)^(3/5:E)*(H:E)^(6/5:E))*3:=by
    apply mul_le_mul _ (f6.trans e6) (by positivity) (by positivity)
    have:0<=(N:E)^(3/5:E)*(H:E)^(6/5:E):=by positivity
    nlinarith
   _ = 300*(N:E)^(3/5:E)*(H:E)^(6/5:E):=by ring
 have c3:∀ k∈rg B1,6*(H:E)*(∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E)) <= 260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) + 950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by
  intro k _;let K:=2^k;have q3:(0:E) < (K:E):=by positivity
  let PP1:=PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p)
  have w4:∀ p∈PP1,∃ t u e0:ℕ,1<=t/\1<=u /\ (pairFiber k p).card<=e0/\e0<=D'/\(e0*t,e0*u)∈pairFiber k p:=by
   intro p hp;rcases mf.mp hp with ⟨_,⟨r0,hr0⟩,hno2⟩
   have f3:∀ a∈pairFiber k p,∀ b∈pairFiber k p,a.1*b.2=a.2*b.1:=by
    intro a ha b hb;have h:¬ ((a.1:ℤ)*(b.2:ℤ)-(a.2:ℤ)*(b.1:ℤ)≠0):=fun hne=>hno2 ⟨a,ha,b,hb,hne⟩
    push Not at h;exact_mod_cast (sub_eq_zero.mp h)
   have g2:1<=r0.1/\1<=r0.2:=by
    have h:=mpd.mp (mf.mp hr0).1;exact ⟨(mfc.mp h.1).1,(mfc.mp h.2).1⟩
   let g0:=Nat.gcd r0.1 r0.2;have k4:0 < g0:=Nat.gcd_pos_of_pos_left _ (by omega);let t:=r0.1/g0;let u:=r0.2/g0;have u8:g0*t=r0.1:=Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _);have u7:g0*u=r0.2:=Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
   have z5:1<=t/\1<=u := ⟨by by_contra h;push Not at h;have h0:t=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at u8;omega,by by_contra h;push Not at h;have h0:u=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at u7;omega⟩
   have o6:Nat.gcd t u=1:=by
    set d:=Nat.gcd t u;have h1:g0*d∣r0.1:=u8 ▸ mul_dvd_mul_left g0 (Nat.gcd_dvd_left _ _);have h2:g0*d∣r0.2:=u7 ▸ mul_dvd_mul_left g0 (Nat.gcd_dvd_right _ _);have hle:g0*d<=g0:=Nat.le_of_dvd k4 (Nat.dvd_gcd h1 h2)
    have b7:0 < d:=Nat.gcd_pos_of_pos_left _ (by omega);nlinarith
   have q6:∀ r∈pairFiber k p,
      let e:=Nat.gcd r.1 r.2
      r=(e*t,e*u)/\1<=e/\e<=D':=by
    intro r hr
    have g9:1<=r.1/\1<=r.2:=by
      have h:=mpd.mp (mf.mp hr).1;exact ⟨(mfc.mp h.1).1,(mfc.mp h.2).1⟩
    set e:=Nat.gcd r.1 r.2;have b6:1<=e:=Nat.gcd_pos_of_pos_left _ (by omega);have f8:e<=D':=(mf.mp hr).2.2.2.2.2;let s1:=r.1/e;let s2:=r.2/e;have hs1:e*s1=r.1:=Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hs2:e*s2=r.2:=Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have g8:1<=s1/\1<=s2 := ⟨by by_contra h;push Not at h;have h0:s1=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at hs1;omega,by by_contra h;push Not at h;have h0:s2=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at hs2;omega⟩
    have j8:Nat.gcd s1 s2=1:=by
      set d:=Nat.gcd s1 s2;have h1:e*d∣r.1:=hs1 ▸ mul_dvd_mul_left e (Nat.gcd_dvd_left _ _);have h2:e*d∣r.2:=hs2 ▸ mul_dvd_mul_left e (Nat.gcd_dvd_right _ _);have hle:e*d<=e:=Nat.le_of_dvd (by omega) (Nat.dvd_gcd h1 h2)
      have b7:0 < d:=Nat.gcd_pos_of_pos_left _ (by omega);nlinarith
    have hts:t*s2=u*s1:=by
      have:(g0*e)*(t*s2)=(g0*e)*(u*s1):=by
        calc
          (g0*e)*(t*s2)=(g0*t)*(e*s2):=by ring
          _ = r0.1*r.2:=by rw [u8,hs2]
          _ = r0.2*r.1:=f3 r0 hr0 r hr
          _ = (g0*u)*(e*s1):=by rw [u7,hs1]
          _ = (g0*e)*(u*s1):=by ring
      exact mul_left_cancel₀ (by positivity) this
    have r8:t=s1:=by
      have h1:Nat.gcd (t*s1) (t*s2)=t:=by rw [Nat.gcd_mul_left,j8,mul_one]
      have h2:Nat.gcd (s1*t) (s1*u)=s1:=by rw [Nat.gcd_mul_left,o6,mul_one]
      calc
        t=Nat.gcd (t*s1) (t*s2):=h1.symm
        _ = Nat.gcd (s1*t) (s1*u):=by rw [mul_comm t s1,hts,mul_comm u s1]
        _ = s1:=h2
    have d6:u=s2:=by
      have:t*s2=t*u:=by rw [hts,← r8,mul_comm]
      exact (mul_left_cancel₀ (by omega) this).symm
    refine ⟨?_,b6,f8⟩;rcases r with ⟨a,b⟩;simp only [Prod.mk.injEq];exact ⟨by rw [r8,hs1],by rw [d6,hs2]⟩
   let eSet:=(pairFiber k p).image (fun r=>Nat.gcd r.1 r.2);have v7:eSet.Nonempty:=⟨_,Finset.mem_image_of_mem _ hr0⟩;let e0:=eSet.max' v7;rcases mim.mp (Finset.max'_mem eSet v7) with ⟨rm,hrm,he0_eq⟩
   have he0_eq':Nat.gcd rm.1 rm.2=e0:=he0_eq;have v3:=q6 rm hrm
   have j0:(pairFiber k p).card<=e0:=by
    have l3:Set.InjOn (fun r:ℕ × ℕ=>Nat.gcd r.1 r.2) (pairFiber k p):=by
      intro a ha b hb heq;dsimp only at heq;rw [(q6 a ha).1,(q6 b hb).1,heq]
    have hsub:eSet⊆Finset.Icc 1 e0:=by
      intro e he;rcases mim.mp he with ⟨r,hr,rfl⟩;exact mfc.mpr ⟨(q6 r hr).2.1,le_max' eSet _ he⟩
    calc
      (pairFiber k p).card=eSet.card:=(Finset.card_image_iff.mpr l3).symm
      _ <= (Finset.Icc 1 e0).card:=clc hsub
      _ = e0:=by rw [Nat.card_Icc];omega
   refine ⟨t,u,e0,z5.1,z5.2,j0,he0_eq' ▸ v3.2.2,?_⟩;rw [← he0_eq',← v3.1];exact hrm
  let B2:ℕ:=Nat.log 2 D'+1
  let Llay:ℕ->Finset (ℕ × ℕ):=fun s =>
   PP1.filter (fun p=>2^s<=(pairFiber k p).card/\(pairFiber k p).card < 2^(s+1))
  have u4:∑ p∈PP1,((pairFiber k p).card:E) <= ∑ s∈rg B2,(2*(2:E)^s*((Llay s).card:E)):=by
   have b8:PP1=(rg B2).biUnion Llay:=by
    ext p;simp only [mbu,mrg,Llay,mf];constructor
    ·
      intro hp;obtain ⟨_,_,e0,_,_,hce,heD',_⟩:=w4 p hp;have u9:1<=(pairFiber k p).card:=card_pos.mpr (mf.mp hp).2.1;have hleD':(pairFiber k p).card<=D':=hce.trans heD';let s:=Nat.log 2 (pairFiber k p).card
      refine ⟨s,?_,hp,Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by norm_num) _⟩
      have:=Nat.log_mono_right (b:=2) hleD';dsimp [B2];omega
    · rintro ⟨_,_,hp,_,_⟩;exact hp
   have v8:Set.PairwiseDisjoint (↑(rg B2):Set ℕ) Llay:=by
    intro s1 _ s2 _ hne;dsimp only [Function.onFun];rw [djl];intro p hp1 hp2;have h1:=(mf.mp hp1).2;have h2:=(mf.mp hp2).2;rcases lt_or_gt_of_ne hne with hlt | hgt
    · have:2^(s1+1)<=2^s2:=Nat.pow_le_pow_right (by norm_num) (by omega);omega
    · have:2^(s2+1)<=2^s1:=Nat.pow_le_pow_right (by norm_num) (by omega);omega
   rw [b8,sum_biUnion v8];apply sls;intro s _
   calc
    ∑ p∈Llay s,((pairFiber k p).card:E)<=∑ _p∈Llay s,(2*(2:E)^s):=by
      apply sls;intro p hp
      have:((pairFiber k p).card:E)<=(2:E)^(s+1):=by exact_mod_cast (mf.mp hp).2.2.le
      rw [pow_succ'] at this;linarith
    _ = 2*(2:E)^s*((Llay s).card:E):=by simp;ring
  have u5:∀ s∈rg B2,((Llay s).card:E) <= 80*(N:E)^2/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^4) + 640*(N:E)*(H:E)/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^2):=by
   intro s _;let L:ℕ:=2^s;have g6:(0:E) < (L:E):=by positivity
   let Tmax:ℕ:=2*N/(K*L*P^2);let Δ:E:=(H:E)/((K:E)*(L:E))
   have e7:∀ p∈Llay s,∃ tu:ℕ × ℕ,1<=tu.1/\tu.1<=Tmax/\1<=tu.2/\tu.2<=20*tu.1 /\
      |((p.1:E)^2*(tu.1:E)-(p.2:E)^2*(tu.2:E))| < Δ:=by
    intro p hp;rcases mf.mp hp with ⟨hp_PP1,hLge,_⟩;obtain ⟨t,u,e0,ht1,hu1,hce,_,hmem⟩:=w4 p hp_PP1;have u6:L<=e0:=hLge.trans hce;have hfl:=(mf.mp hmem).2;have hp_PP:=(mf.mp hp_PP1).1
    have q4:=mpd.mp (mf.mp hp_PP).1;have w3:=mfo.mp q4.1;have w0:=mfo.mp q4.2
    have d9:t<=Tmax:=by
      apply Nat.le_div_iff_mul_le (by positivity) |>.mpr
      calc
        t*(K*L*P^2)<=t*(K*e0*p.1^2) :=Nat.mul_le_mul_left t (Nat.mul_le_mul (Nat.mul_le_mul_left K u6) (Nat.pow_le_pow_left w3.1 2))
        _ = K*(p.1^2*(e0*t)):=by ring
        _ <= 2*N:=hfl.1
    have v9:|((p.1:E)^2*(t:E)-(p.2:E)^2*(u:E))| < Δ:=by
      have h1:(K:ℤ) * |((p.1:ℤ)^2*((e0*t:ℕ):ℤ)-(p.2:ℤ)^2*((e0*u:ℕ):ℤ))| < (H:ℤ) :=hfl.2.2.2.1;have v4:(p.1:ℤ)^2*((e0*t:ℕ):ℤ)-(p.2:ℤ)^2*((e0*u:ℕ):ℤ) = (e0:ℤ)*((p.1:ℤ)^2*(t:ℤ)-(p.2:ℤ)^2*(u:ℤ)):=by push_cast;ring
      rw [v4,abs_mul,aon (ncn e0)] at h1;have h1R:(K:E)*((e0:E) * |((p.1:E)^2*(t:E)-(p.2:E)^2*(u:E))|) < (H:E):=by exact_mod_cast h1
      have hKL:(K:E)*(L:E)<=(K:E)*(e0:E) :=mll (by exact_mod_cast u6) q3.le;have h2:(K:E)*(L:E) * |((p.1:E)^2*(t:E)-(p.2:E)^2*(u:E))| < (H:E):=by nlinarith [abs_nonneg ((p.1:E)^2*(t:E)-(p.2:E)^2*(u:E))]
      dsimp [Δ];rw [lt_div_iff₀ (by positivity)];linarith
    have d5:u<=20*t:=by
      have h1:(p.2:E)^2*(u:E)<=(p.1:E)^2*(t:E)+Δ:=by linarith [(abs_le.mp v9.le).1]
      have m7:(P:E)^2*(u:E)<=(p.2:E)^2*(u:E) :=mlr (pow_le_pow_left₀ q0.le (by exact_mod_cast w0.1) 2) (ncn u)
      have m3:(p.1:E)^2*(t:E)<=4*(P:E)^2*(t:E):=by
        have h1p:(p.1:E)<=2*(P:E):=by exact_mod_cast w3.2.le
        have hsq:(p.1:E)^2<=4*(P:E)^2:=by nlinarith [(ncn p.1:(0:E)<=p.1)]
        exact mlr hsq (ncn t)
      have hΔ_le:Δ<=(P:E)^2*(t:E):=by
        have r5:(1:E)<=(K:E)*(L:E):=by
          have:1<=K*L:=Nat.mul_pos (pow_pos (by norm_num:0 < 2) k) (pow_pos (by norm_num:0 < 2) s)
          exact_mod_cast this
        have hΔH:Δ<=(H:E):=div_le_self v0.le r5;have m1:(H:E)<=4*(P:E):=by exact_mod_cast hHP
        have h4P:4*(P:E)<=(P:E)^2:=by
          have:(4:E)<=(P:E):=by exact_mod_cast hP
          nlinarith
        have htR:(1:E)<=(t:E):=by exact_mod_cast ht1
        nlinarith [sq_nonneg (P:E)]
      have:(P:E)^2*(u:E)<=20*(P:E)^2*(t:E):=by linarith [mul_nonneg (sq_nonneg (P:E)) (ncn t)]
      have huR:(u:E)<=20*(t:E):=by nlinarith [sq_pos_of_pos q0]
      exact_mod_cast huR
    exact ⟨(t,u),ht1,d9,hu1,d5,v9⟩
   let tuOf:(ℕ × ℕ)->ℕ × ℕ:=fun p=>if h:p∈Llay s then Classical.choose (e7 p h) else (1,1)
   have v1:∀ p∈Llay s,1<=(tuOf p).1/\(tuOf p).1<=Tmax/\1<=(tuOf p).2/\(tuOf p).2<=20*(tuOf p).1 /\
      |((p.1:E)^2*((tuOf p).1:E)-(p.2:E)^2*((tuOf p).2:E))| < Δ:=by
    intro p hp;simp only [tuOf,hp,↓reduceDIte];exact Classical.choose_spec (e7 p hp)
   let TUset:Finset (ℕ × ℕ) :=(Finset.Icc 1 Tmax).biUnion (fun t=>(Finset.Icc 1 (20*t)).image (fun u=>(t,u)))
   have k6:∀ tu∈TUset,(((Llay s).filter (fun p=>tuOf p=tu)).card:E)<=1+16*Δ/(tu.1:E):=by
    intro tu htu;rcases mbu.mp htu with ⟨t0,ht0,htu_img⟩;rcases mim.mp htu_img with ⟨u0,hu0,rfl⟩;dsimp only;have q9:(0:E) < (t0:E):=by exact_mod_cast (mfc.mp ht0).1
    let F:=(Llay s).filter (fun p=>tuOf p=(t0,u0));let α0:E:=Real.sqrt ((u0:E)/(t0:E))
    have g1:∀ p∈F,|(p.1:E)/(p.2:E)-α0| <= 2*Δ/((P:E)^2*(t0:E)):=by
      intro p hp;rcases mf.mp hp with ⟨hp_L,htu_eq⟩;have hsp:=v1 p hp_L;rw [htu_eq] at hsp;have hp_PP:=(mf.mp (mf.mp hp_L).1).1;have q4:=mpd.mp (mf.mp hp_PP).1;have w3:=mfo.mp q4.1
      have w0:=mfo.mp q4.2;have g3:(0:E) < (p.1:E):=by exact_mod_cast (show 0 < p.1 by omega)
      have w8:(0:E) < (p.2:E):=by exact_mod_cast (show 0 < p.2 by omega)
      have j5:(1/2:E)<=(p.1:E)/(p.2:E)+α0:=by
        have h1:(1/2:E)<=(p.1:E)/(p.2:E):=by
          rw [div_le_div_iff₀ (by norm_num) w8];have h1':(P:E)<=(p.1:E):=by exact_mod_cast w3.1
          have h2':(p.2:E)<=2*(P:E):=by exact_mod_cast w0.2.le
          linarith
        linarith [Real.sqrt_nonneg ((u0:E)/(t0:E))]
      have e8:((p.1:E)/(p.2:E)-α0)*((p.1:E)/(p.2:E)+α0) = ((p.1:E)^2*(t0:E)-(p.2:E)^2*(u0:E))/((p.2:E)^2*(t0:E)):=by
        have hsq:α0^2=(u0:E)/(t0:E):=Real.sq_sqrt (by positivity);have h1:((p.1:E)/(p.2:E)-α0)*((p.1:E)/(p.2:E)+α0) = ((p.1:E)/(p.2:E))^2-α0^2:=by ring
        rw [h1,hsq];field_simp [w8.ne',q9.ne']
      have e4:|(p.1:E)/(p.2:E)-α0| * ((p.1:E)/(p.2:E)+α0) <= Δ/((P:E)^2*(t0:E)):=by
        dsimp only at hsp;rw [← aop (by linarith:0 < (p.1:E)/(p.2:E)+α0),← abs_mul,e8,abs_div,aop (mul_pos (sq_pos_of_pos w8) q9)]
        have e9:(P:E)^2*(t0:E)<=(p.2:E)^2*(t0:E) :=mlr (pow_le_pow_left₀ q0.le (by exact_mod_cast w0.1) 2) q9.le;exact div_le_div₀ (by positivity) hsp.2.2.2.2.le (by positivity) e9
      have l9:(1/2:E) * |(p.1:E)/(p.2:E)-α0| <= Δ/((P:E)^2*(t0:E)):=by
        calc
          (1/2:E) * |(p.1:E)/(p.2:E)-α0|
            = |(p.1:E)/(p.2:E)-α0| * (1/2):=mul_comm _ _
          _ <= |(p.1:E)/(p.2:E)-α0| * ((p.1:E)/(p.2:E)+α0) :=mll j5 (abs_nonneg _)
          _ <= Δ/((P:E)^2*(t0:E)):=e4
      have h2Δ:2*Δ/((P:E)^2*(t0:E))=2*(Δ/((P:E)^2*(t0:E))):=by ring
      linarith
    have c5:∀ p1∈F,∀ p2∈F,p1≠p2 -> 1/(4*(P:E)^2) <= |(p1.1:E)/(p1.2:E)-(p2.1:E)/(p2.2:E)|:=by
      intro p1 hp1 p2 hp2 hne;have z3:=mf.mp (mf.mp (mf.mp (mf.mp hp1).1).1).1;have k5:=mf.mp (mf.mp (mf.mp (mf.mp hp2).1).1).1;have e2:=mfo.mp (mpd.mp z3.1).2
      have o9:=mfo.mp (mpd.mp k5.1).2
      have j9:(p1.1:ℤ)*(p2.2:ℤ)-(p2.1:ℤ)*(p1.2:ℤ)≠0:=by
        intro h0;have k7:p1.1*p2.2=p2.1*p1.2:=by exact_mod_cast (sub_eq_zero.mp h0)
        have hd1:p1.1∣p2.1*p1.2:=⟨p2.2,by linarith⟩;rcases z3.2.1.dvd_mul.mp hd1 with h11 | h12
        ·
          have e1:p1.1=p2.1:=(Nat.prime_dvd_prime_iff_eq z3.2.1 k5.2.1).mp h11
          have y7:p1.2=p2.2:=by
           rw [e1] at k7;exact (mul_left_cancel₀ k5.2.1.ne_zero k7).symm
          exact hne (Prod.ext e1 y7)
        · exact z3.2.2.2 ((Nat.prime_dvd_prime_iff_eq z3.2.1 z3.2.2.1).mp h12)
      have e3:(1:E) <= |(p1.1:E)*(p2.2:E)-(p2.1:E)*(p1.2:E)|:=by exact_mod_cast Int.one_le_abs j9
      have w5:(0:E) < (p1.2:E):=by exact_mod_cast z3.2.2.1.pos
      have q5:(0:E) < (p2.2:E):=by exact_mod_cast k5.2.2.1.pos
      have heq:(p1.1:E)/(p1.2:E)-(p2.1:E)/(p2.2:E) = ((p1.1:E)*(p2.2:E)-(p2.1:E)*(p1.2:E))/((p1.2:E)*(p2.2:E)):=by field_simp [w5.ne',q5.ne']
      rw [heq,abs_div,aop (mul_pos w5 q5)]
      have e9:(p1.2:E)*(p2.2:E)<=4*(P:E)^2:=by
        have h1:(p1.2:E)<=2*(P:E):=by exact_mod_cast e2.2.le
        have h2:(p2.2:E)<=2*(P:E):=by exact_mod_cast o9.2.le
        calc
          _ <= (2*(P:E))*(2*(P:E)):=mul_le_mul h1 h2 q5.le (by positivity)
          _ = 4*(P:E)^2:=by ring
      exact div_le_div₀ (by norm_num) e3 (mul_pos w5 q5) e9
    have m2:=R6 F (fun p=>(p.1:E)/(p.2:E))
      (by positivity) (by positivity) g1 c5
    have v4:1+2*(2*Δ/((P:E)^2*(t0:E)))/(1/(4*(P:E)^2)) = 1+16*Δ/(t0:E):=by field_simp [q0.ne',q9.ne'];ring
    linarith
   have o7:(Llay s).card=∑ tu∈TUset,((Llay s).filter (fun p=>tuOf p=tu)).card:=by
    rw [← card_biUnion]
    ·
      congr 1;ext p;simp only [mbu,mf];constructor
      ·
        intro hp;have hsp:=v1 p hp;refine ⟨tuOf p,?_,hp,rfl⟩;exact mbu.mpr ⟨(tuOf p).1,mfc.mpr ⟨hsp.1,hsp.2.1⟩,mim.mpr ⟨(tuOf p).2,mfc.mpr ⟨hsp.2.2.1,hsp.2.2.2.1⟩,Prod.mk.eta⟩⟩
      · rintro ⟨_,_,hp,_⟩;exact hp
    ·
      intro a _ b _ hne;dsimp only [Function.onFun];rw [djl];intro p h1 h2;exact hne ((mf.mp h1).2.symm.trans (mf.mp h2).2)
   have j6:∑ tu∈TUset,(1+16*Δ/(tu.1:E)) <= 20*(Tmax:E)^2+320*(Tmax:E)*Δ:=by
    have v8:Set.PairwiseDisjoint (↑(Finset.Icc 1 Tmax):Set ℕ)
        (fun t=>(Finset.Icc 1 (20*t)).image (fun u=>(t,u))):=by
      intro t1 _ t2 _ hne;dsimp only [Function.onFun];rw [djl];intro x hx1 hx2;rcases mim.mp hx1 with ⟨u1,_,rfl⟩;rcases mim.mp hx2 with ⟨u2,_,heq⟩;exact hne (congrArg Prod.fst heq).symm
    rw [sum_biUnion v8]
    have b3:∀ t∈Finset.Icc 1 Tmax,∑ tu∈(Finset.Icc 1 (20*t)).image (fun u=>(t,u)),(1+16*Δ/(tu.1:E)) = 20*(t:E)+320*Δ:=by
      intro t ht;have y3:(0:E) < (t:E):=by exact_mod_cast (mfc.mp ht).1
      rw [Finset.sum_image (fun a _ b _ h=>(Prod.mk.inj h).2)];simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul];push_cast;field_simp [y3.ne'];ring
    rw [sum_congr rfl b3,sum_add_distrib]
    have hs1:∑ t∈Finset.Icc 1 Tmax,(20*(t:E))<=20*(Tmax:E)^2:=by
      calc
        _ <= ∑ _t∈Finset.Icc 1 Tmax,(20*(Tmax:E)):=by
          apply sls;intro t ht
          have:(t:E)<=(Tmax:E):=by exact_mod_cast (mfc.mp ht).2
          linarith
        _ = ((Finset.Icc 1 Tmax).card:E)*(20*(Tmax:E)):=by simp
        _ = 20*(Tmax:E)^2:=by rw [Nat.card_Icc];simp only [Nat.add_sub_cancel];ring
    have hs2:∑ _t∈Finset.Icc 1 Tmax,(320*Δ)=320*(Tmax:E)*Δ:=by simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul];ring
    linarith
   have j1:(Tmax:E)<=2*(N:E)/((K:E)*(L:E)*(P:E)^2):=by
    rw [le_div_iff₀ (by positivity)]
    have:Tmax*(K*L*P^2)<=2*N:=Nat.div_mul_le_self (2*N) (K*L*P^2)
    exact_mod_cast this
   have j2:(K:E)*(L:E)=(2:E)^k*(2:E)^s:=by dsimp [K,L];push_cast;rfl
   calc
    ((Llay s).card:E)=∑ tu∈TUset,(((Llay s).filter (fun p=>tuOf p=tu)).card:E):=by rw [o7,Nat.cast_sum]
    _ <= ∑ tu∈TUset,(1+16*Δ/(tu.1:E)):=sls k6
    _ <= 20*(Tmax:E)^2+320*(Tmax:E)*Δ:=j6
    _ <= 20*(2*(N:E)/((K:E)*(L:E)*(P:E)^2))^2 + 320*(2*(N:E)/((K:E)*(L:E)*(P:E)^2))*((H:E)/((K:E)*(L:E))):=by
      have:=pow_le_pow_left₀ (ncn Tmax) j1 2
      dsimp [Δ];gcongr
    _ = 80*(N:E)^2/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^4) + 640*(N:E)*(H:E)/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^2):=by rw [j2];ring
  have o3:∀ s∈rg B2,12*(H:E)*(2:E)^s*((Llay s).card:E) <= 52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))*((2:E)^s)^(1/3:E) + 310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by
   intro s hs
   have d7:((Llay s).card:E)<=(P:E)^2 := (by exact_mod_cast ((card_filter_le _ _).trans (card_filter_le _ _)) :
      ((Llay s).card:E)<=(PrimePairs.card:E)).trans u3
   have hbd:=u5 s hs;let X1:E:=80*(N:E)^2/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^4);let X2:E:=640*(N:E)*(H:E)/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^2)
   have e5:((Llay s).card:E)<=min ((P:E)^2) X1+min ((P:E)^2) X2:=by
    have h1:min ((P:E)^2) (X1+X2)<=min ((P:E)^2) X1+min ((P:E)^2) X2:=by
      rcases le_total ((P:E)^2) X1 with h1 | h1 <;> rcases le_total ((P:E)^2) X2 with h2 | h2
      · rw [min_eq_left h1,min_eq_left h2];linarith [min_le_left ((P:E)^2) (X1+X2),sq_nonneg (P:E)]
      · rw [min_eq_left h1,min_eq_right h2];linarith [min_le_left ((P:E)^2) (X1+X2),show 0<=X2 by positivity]
      · rw [min_eq_right h1,min_eq_left h2];linarith [min_le_left ((P:E)^2) (X1+X2),show 0<=X1 by positivity]
      · rw [min_eq_right h1,min_eq_right h2];exact min_le_right _ _
    exact (le_min d7 hbd).trans h1
   have q2:(0:E) < (2:E)^k:=by positivity
   have w6:(0:E) < (2:E)^s:=by positivity
   have hm1:min ((P:E)^2) X1<=(80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E)):=by
    have h:=R4 (A:=(P:E)^2) (B:=X1) (θ:=2/3)
      (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hA:((P:E)^2)^(2/3:E)=(P:E)^(4/3:E):=by rw [← rpn (P:E) 2,← rpm q0.le];norm_num
    have hB:X1^(1-2/3:E)=(80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E))*(P:E)^(-(4/3:E)):=by
      dsimp [X1];norm_num
      rw [div_rpow (by positivity) (by positivity),mul_rpow (by norm_num) (by positivity),mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),← rpn (N:E) 2,← rpm z4.le,← rpn ((2:E)^k) 2,← rpm q2.le,← rpn ((2:E)^s) 2,← rpm w6.le,← rpn (P:E) 4,← rpm q0.le]
      norm_num;rw [div_eq_mul_inv,mul_inv,mul_inv,← rpow_neg q2.le,← rpow_neg w6.le,← rpow_neg q0.le];ring
    rw [hA,hB] at h;have hPc:(P:E)^(4/3:E)*(P:E)^(-(4/3:E))=1:=by rw [← rpa q0];simp
    have hre:(P:E)^(4/3:E)*((80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E))*(P:E)^(-(4/3:E))) = (80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E)):=by
      calc
        _ = (80:E)^(1/3:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) * ((2:E)^s)^(-(2/3:E))*((P:E)^(4/3:E)*(P:E)^(-(4/3:E))):=by ring
        _ = _:=by rw [hPc,mul_one]
    rwa [hre] at h
   have hm2:min ((P:E)^2) X2<=(640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E)):=by
    have h:=R4 (A:=(P:E)^2) (B:=X2) (θ:=1/2)
      (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hA:((P:E)^2)^(1/2:E)=(P:E):=by rw [← rpn (P:E) 2,← rpm q0.le];norm_num
    have hB:X2^(1-1/2:E)=(640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E))*(P:E)⁻¹:=by
      dsimp [X2];norm_num
      rw [div_rpow (by positivity) (by positivity),mul_rpow (by positivity) v0.le,mul_rpow (by norm_num) z4.le,mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),← rpn ((2:E)^k) 2,← rpm q2.le,← rpn ((2:E)^s) 2,← rpm w6.le,← rpn (P:E) 2,← rpm q0.le]
      norm_num;rw [div_eq_mul_inv,mul_inv,mul_inv,Real.rpow_neg_one,Real.rpow_neg_one];ring
    rw [hA,hB] at h;have hPc:(P:E)*(P:E)⁻¹=1:=mul_inv_cancel₀ q0.ne'
    have hre:(P:E)*((640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E))*(P:E)⁻¹) = (640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E)):=by
      calc
        _ = (640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E))*((P:E)*(P:E)⁻¹):=by ring
        _ = _:=by rw [hPc,mul_one]
    rwa [hre] at h
   have h80:12*(80:E)^(1/3:E)<=52:=by
    have hle:(80:E)<=(52/12:E)^3:=by norm_num
    have hrp:=rpl (by norm_num) hle (by norm_num:(0:E)<=1/3);rw [← rpn (52/12:E) 3,← rpm (by norm_num)] at hrp;norm_num at hrp;linarith
   have l8:12*(640:E)^(1/2:E)<=310:=by
    have hle:(640:E)<=(310/12:E)^2:=by norm_num
    have hrp:=rpl (by norm_num) hle (by norm_num:(0:E)<=1/2);rw [← rpn (310/12:E) 2,← rpm (by norm_num)] at hrp;norm_num at hrp;linarith
   have l5:(2:E)^s*((2:E)^s)^(-(2/3:E))=((2:E)^s)^(1/3:E):=by
    conv_lhs=>arg 1;rw [← rpow_one ((2:E)^s)]
    rw [← rpa w6];norm_num
   have hL0:(2:E)^s*((2:E)^s)^(-(1:E))=1:=by rw [Real.rpow_neg_one];exact mul_inv_cancel₀ w6.ne'
   have l6:(H:E)*(H:E)^(1/2:E)=(H:E)^(3/2:E):=by
    conv_lhs=>arg 1;rw [← rpow_one (H:E)]
    rw [← rpa v0];norm_num
   have ht1:12*(H:E)*(2:E)^s*min ((P:E)^2) X1 <= 52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))*((2:E)^s)^(1/3:E):=by
    calc
      _ <= 12*(H:E)*(2:E)^s*((80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E))) :=mll hm1 (by positivity)
      _ = (12*(80:E)^(1/3:E))*((H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) * ((2:E)^s*((2:E)^s)^(-(2/3:E)))):=by ring
      _ = (12*(80:E)^(1/3:E))*((H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) * ((2:E)^s)^(1/3:E)):=by rw [l5]
      _ <= 52*((H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))*((2:E)^s)^(1/3:E)) :=mlr h80 (by positivity)
      _ = _:=by ring
   have ht2:12*(H:E)*(2:E)^s*min ((P:E)^2) X2 <= 310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by
    calc
      _ <= 12*(H:E)*(2:E)^s*((640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E))) :=mll hm2 (by positivity)
      _ = (12*(640:E)^(1/2:E))*(((H:E)*(H:E)^(1/2:E))*(N:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s*((2:E)^s)^(-(1:E)))):=by ring
      _ = (12*(640:E)^(1/2:E))*((H:E)^(3/2:E)*(N:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*1):=by rw [l6,hL0]
      _ <= 310*((H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))):=by rw [mul_one];exact mlr l8 (by positivity)
      _ = _:=by ring
   have m4:=mll e5 (by positivity:(0:E)<=12*(H:E)*(2:E)^s);linarith
  have c9:∀ s∈rg B2,(2:E)^s<=(D':E):=by
   intro s hs;have hs':s<=Nat.log 2 D':=by have:=mrg.mp hs;dsimp [B2] at this;omega
   have h1:2^s<=2^(Nat.log 2 D'):=Nat.pow_le_pow_right (by norm_num) hs';have h2:2^(Nat.log 2 D')<=D':=Nat.pow_log_le_self 2 (by omega);exact_mod_cast h1.trans h2
  have o4:∑ s∈rg B2,((2:E)^s)^(1/3:E)<=5*(D':E)^(1/3:E):=by
   have h:=B7 r6 (by norm_num:(0:E) < 1/3) c9
   have hc:1/(1-(2:E)^(-(1/3:E)))<=5:=by
    have h2:(2:E)^(-(1/3:E))<=4/5:=by
      rw [rpow_neg (by norm_num)]
      have hle:(5/4:E)<=(2:E)^(1/3:E):=by
        have h3:(5/4:E)^3<=(2:E):=by norm_num
        have hrp:=rpl (by positivity) h3 (by norm_num:(0:E)<=1/3);rw [← rpn (5/4:E) 3,← rpm (by norm_num)] at hrp;norm_num at hrp;exact hrp
      have v5:=inv_anti₀ (by norm_num:(0:E) < 5/4) hle;norm_num at v5;exact v5
    have u9:0 < 1-(2:E)^(-(1/3:E)):=by linarith
    rw [div_le_iff₀ u9];linarith
   exact h.trans (mlr hc (by positivity))
  have c7:(B2:E)<=3*(D':E)^(1/3:E):=by
   have h1:∀ m:ℕ,(m+1:E)<=3*((2:E)^m)^(1/3:E):=by
    intro m
    have l0:((m+1:ℕ):E)^3<=27*(2:E)^m:=by
      have y8:(m+1)^3<=27*2^m:=by
        induction m with
        | zero=>norm_num
        | succ n ih =>
          by_cases hn:n<=2
          · interval_cases n <;> norm_num
          ·
           have hn3:3<=n:=by omega
           have f1:(n+2)^3<=2*(n+1)^3:=by
            have h1:(n+1)^3=n^3+3*n^2+3*n+1:=by ring
            have h2:(n+2)^3=n^3+6*n^2+12*n+8:=by ring
            have h3:3*n^2<=n^3:=by nlinarith
            have h4:9*n+7<=3*n^2+3*n+1:=by nlinarith
            omega
           calc
            (n+2)^3<=2*(n+1)^3:=f1
            _ <= 2*(27*2^n):=Nat.mul_le_mul_left 2 ih
            _ = 27*2^(n+1):=by rw [pow_succ];ring
      exact_mod_cast y8
    have hrp:=rpl (by positivity) l0 (by norm_num:(0:E)<=1/3);rw [← rpn _ 3,← rpm (by positivity),mul_rpow (by norm_num) (by positivity)] at hrp;norm_num at hrp;exact hrp
   have h2:=h1 (Nat.log 2 D');have h3:((2:E)^(Nat.log 2 D'))^(1/3:E)<=(D':E)^(1/3:E) :=rpl (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega)) (by norm_num);have l7:(B2:E)=(Nat.log 2 D':E)+1:=by dsimp [B2];push_cast;rfl
   linarith
  calc
   6*(H:E)*∑ p∈PP1,((pairFiber k p).card:E)
      <= 6*(H:E)*∑ s∈rg B2,(2*(2:E)^s*((Llay s).card:E)) :=
    mll u4 (by positivity)
   _ = ∑ s∈rg B2,(12*(H:E)*(2:E)^s*((Llay s).card:E)):=by rw [mul_sum];apply sum_congr rfl;intro s _;ring
   _ <= ∑ s∈rg B2,(52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))*((2:E)^s)^(1/3:E) + 310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))) :=sls o3
   _ = (52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))) * (∑ s∈rg B2,((2:E)^s)^(1/3:E)) + (B2:E)*(310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))):=by rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
   _ <= (52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)))*(5*(D':E)^(1/3:E)) + (3*(D':E)^(1/3:E))*(310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))) := add_le_add (mll o4 (by positivity))
             (mlr c7 (by positivity))
   _ <= 260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) + 950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by
    have:0<=(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by positivity
    linarith
 have m6:∑ k∈rg B1,6*(H:E)*(∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E)) <= 800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E) + 2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by
  have k3:∑ k∈rg B1,((2:E)^k)^(-(2/3:E))<=3:=by
   have h:=P0 B1 (α:=2/3) (by norm_num)
   have hc:1/(1-(2:E)^(-(2/3:E)))<=3:=by
    have h2:(2:E)^(-(2/3:E))<=2/3:=by
      rw [rpow_neg (by norm_num)]
      have hle:(3/2:E)<=(2:E)^(2/3:E):=by
        have h3:(3/2:E)^3<=(2:E)^2:=by norm_num
        have hrp:=rpl (by positivity) h3 (by norm_num:(0:E)<=1/3);rw [← rpn (3/2:E) 3,← rpm (by norm_num),← rpn (2:E) 2,← rpm (by norm_num)] at hrp;norm_num at hrp;exact hrp
      have v5:=inv_anti₀ (by norm_num:(0:E) < 3/2) hle;norm_num at v5;exact v5
    have u9:0 < 1-(2:E)^(-(2/3:E)):=by linarith
    rw [div_le_iff₀ u9];linarith
   exact h.trans hc
  have b4:∑ k∈rg B1,((2:E)^k)^(-(1:E))<=2:=by
   have h:=P0 B1 (α:=1) (by norm_num);norm_num at h;exact h
  calc
   _ <= ∑ k∈rg B1,(260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) + 950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))) :=sls c3
   _ = (260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E)) * (∑ k∈rg B1,((2:E)^k)^(-(2/3:E))) + (950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)) * (∑ k∈rg B1,((2:E)^k)^(-(1:E))):=by rw [sum_add_distrib,← mul_sum,← mul_sum]
   _ <= (260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E))*3 + (950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E))*2 := add_le_add (mll k3 (by positivity))
             (mll b4 (by positivity))
   _ <= 800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E) + 2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by
    have h1:0<=(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E):=by positivity
    have h2:0<=(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by positivity
    linarith
 have d4:∑ k∈rg B1,(2*(2:E)^k*((T1 k).card:E)) <= (∑ k∈rg B1,2*min ((2:E)^k*(P:E)^3)
           (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2))) +
   (∑ k∈rg B1,6*(H:E)*(∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E))):=by
  rw [← sum_add_distrib];exact sls o1
 linarith
theorem C1 {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:4<=P)
  (hHP:H<=4*P) (hD:1<=D) (hDH:D<=H) (hD':1<=D') :
  (D0 N H P D D':E) <= 6000*(N:E)*(H:E)^2/(P:E)^3 + 200*(N:E)*(H:E)/(P:E)^3 + 200000*(H:E)^3 + min (10^7*(N:E)*(H:E)/(P:E)^(3/2:E))
     (4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E)) +
   300*(N:E)^(3/5:E)*(H:E)^(6/5:E) +
   800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E) +
   2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by
 classical
 let R3:=(T6 P).filter (fun t=>Q1 (T2 N H P D D' t));let R2:=(T6 P).filter (fun t=>R7 (T2 N H P D D' t));let R1:=(T6 P).filter (fun t=>M0 (T2 N H P D D' t))
 let R0:=(T6 P).filter (fun t=>T2 N H P D D' t=∅)
 have q5:(D0 N H P D D':E) = (∑ t∈R3,((T2 N H P D D' t).card:E)) + (∑ t∈R2,((T2 N H P D D' t).card:E)) + (∑ t∈R1,((T2 N H P D D' t).card:E)):=by
  unfold D0;rw [Nat.cast_sum]
  have h1:=(Finset.sum_filter_add_sum_filter_not (T6 P)
   (fun t=>Q1 (T2 N H P D D' t))
   (fun t=>((T2 N H P D D' t).card:E))).symm
  let Rest1:=(T6 P).filter (fun t=>¬ Q1 (T2 N H P D D' t))
  have h2:=(Finset.sum_filter_add_sum_filter_not Rest1
   (fun t=>R7 (T2 N H P D D' t))
   (fun t=>((T2 N H P D D' t).card:E))).symm
  let Rest2:=Rest1.filter (fun t=>¬ R7 (T2 N H P D D' t))
  have q1:Rest1.filter (fun t=>R7 (T2 N H P D D' t))=R2:=by
   ext t;simp only [Rest1,R2,mf];constructor
   · rintro ⟨⟨ht,_⟩,h2⟩;exact ⟨ht,h2⟩
   · rintro ⟨ht,h2⟩;exact ⟨⟨ht,h2.1⟩,h2⟩
  have q0:∑ t∈Rest2,((T2 N H P D D' t).card:E) = ∑ t∈R1,((T2 N H P D D' t).card:E):=by
   have h3:=(Finset.sum_filter_add_sum_filter_not Rest2
    (fun t=>(T2 N H P D D' t).Nonempty)
    (fun t=>((T2 N H P D D' t).card:E))).symm
   have q2:Rest2.filter (fun t=>(T2 N H P D D' t).Nonempty)=R1:=by
    ext t;simp only [Rest2,Rest1,R1,mf];dsimp only [M0];tauto
   have q3:∑ t∈Rest2.filter (fun t=>¬ (T2 N H P D D' t).Nonempty),((T2 N H P D D' t).card:E)=0:=by
    apply Finset.sum_eq_zero;intro t ht;have q4:=Finset.not_nonempty_iff_eq_empty.mp (mf.mp ht).2;rw [q4,Finset.card_empty,Nat.cast_zero]
   rw [h3,q2,q3,add_zero]
  rw [h1,h2,q1,q0];ring
 have h3:=H8 (D:=D) (D':=D') hN hH (by omega:1<=P);have h2:=H9 (D:=D) (D':=D') hN hH hP hHP;have h1:=B0 hN hH hP hHP hD hDH hD';linarith
end
section
open Classical
lemma M8 {H:ℕ} (hH:1<=H) {β:E} (hβ:0 < β) :
  ((Nat.log 2 H+1:ℕ):E)<=(2/β+1)*(H:E)^β:=by
 have hHR:(1:E)<=(H:E):=by exact_mod_cast hH
 have q1:(0:E) < (H:E):=by linarith
 have q6:((2:E)^(Nat.log 2 H))<=(H:E):=by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
 have q4:((Nat.log 2 H:ℕ):E)*Real.log 2<=Real.log (H:E):=by
  have h1:=log_le_log (by positivity) q6;rwa [log_pow] at h1
 have q0:(1/2:E) < Real.log 2:=by linarith [log_two_gt_d9]
 have q5:Real.log (H:E)<=(H:E)^β/β:=by
  have h1:Real.log ((H:E)^β)<=(H:E)^β-1 :=log_le_sub_one_of_pos (rpow_pos_of_pos q1 β);rw [log_rpow q1] at h1;rw [le_div_iff₀ hβ];linarith
 have q2:((Nat.log 2 H:ℕ):E)<=(2/β)*(H:E)^β:=by
  have h1:((Nat.log 2 H:ℕ):E)*(1/2)<=(H:E)^β/β:=by
   have hnn:(0:E)<=((Nat.log 2 H:ℕ):E):=ncn _
   have:=mll q0.le hnn
   linarith
  have h2:(2/β)*(H:E)^β=2*((H:E)^β/β):=by ring
  linarith
 have q3:(1:E)<=(H:E)^β:=one_le_rpow hHR hβ.le;push_cast;linarith
lemma Q8 {C α:E} (hC:0 < C) (hα:0 < α) (m:ℕ) :
  ∃ H₀:ℕ,1000<=H₀/\∀ H:ℕ,H₀<=H -> C*((Nat.log 2 H+1:ℕ):E)^m<=(H:E)^α:=by
 let β:E:=α/(2*((m:E)+1));have hβ_pos:0 < β:=by positivity
 let K:E:=C*(2/β+1)^m;have q5:0 < K:=by positivity
 let H₀:ℕ:=max 1000 (⌈K^(2/α)⌉₊+1);refine ⟨H₀,lml _ _,?_⟩;intro H hH;have q2:1<=H:=by omega
 have q4:(1:E)<=(H:E):=by exact_mod_cast q2
 have q1:(0:E) < (H:E):=by linarith
 have q3:K^(2/α)<=(H:E):=by
  have h1:(⌈K^(2/α)⌉₊:E)<=(H:E):=by exact_mod_cast (ltr (by omega) hH)
  exact (Nat.le_ceil _).trans h1
 have q0:K<=(H:E)^(α/2):=by
  have hrp:=rpl (by positivity) q3 (by positivity:(0:E)<=α/2);rw [← rpm q5.le] at hrp;have q7:(2/α)*(α/2)=1:=by field_simp [hα.ne']
  rwa [q7,rpow_one] at hrp
 have q8:=M8 q2 hβ_pos;have q6:=pow_le_pow_left₀ (ncn _) q8 m;rw [mul_pow,← rpn ((H:E)^β) m,← rpm q1.le] at q6
 have hmβ_le:β*(m:E)<=α/2:=by
  dsimp [β];rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
 have hH_mβ:(H:E)^(β*(m:E))<=(H:E)^(α/2) :=rpe q4 hmβ_le
 calc
  C*((Nat.log 2 H+1:ℕ):E)^m
    <= C*((2/β+1)^m*(H:E)^(β*(m:E))) :=
   mll q6 hC.le
  _ = K*(H:E)^(β*(m:E)):=by dsimp [K];ring
  _ <= (H:E)^(α/2)*(H:E)^(α/2) :=mul_le_mul q0 hH_mβ (by positivity) (by positivity)
  _ = (H:E)^α:=by rw [← rpa q1];congr 1;ring
lemma S8 (a b:ℕ) (ha:2<=a) :
  ∑ n∈Finset.Icc a b,(1:E)/(n:E)^2<=1/((a:E)-1):=by
 have q5:(0:E) < (a:E)-1:=by
  have:(2:E)<=(a:E):=by exact_mod_cast ha
  linarith
 by_cases hab:a<=b
 ·
  have q3:∀ n∈Finset.Icc a b,(1:E)/(n:E)^2<=1/((n:E)-1)-1/(n:E):=by
   intro n hn;have q4:a<=n:=(mfc.mp hn).1;have hn2:(2:E)<=(n:E):=by exact_mod_cast (ltr ha q4)
   have q1:(0:E) < (n:E):=by linarith
   have q0:(0:E) < (n:E)-1:=by linarith
   have q6:1/((n:E)-1)-1/(n:E)=1/(((n:E)-1)*(n:E)):=by field_simp [q0.ne',q1.ne'];ring
   rw [q6];exact dll (by norm_num) (by positivity) (by nlinarith)
  have q2:∀ m:ℕ,a<=m -> ∑ n∈Finset.Icc a m,(1/((n:E)-1)-1/(n:E)) = 1/((a:E)-1)-1/(m:E):=by
   intro m hm
   induction m,hm using Nat.le_induction with
   | base=>simp
   | succ k hk ih =>
    have q8:Finset.Icc a (k+1)=insert (k+1) (Finset.Icc a k):=by ext x;simp only [mfc,Finset.mem_insert];omega
    rw [q8,Finset.sum_insert (by simp),ih];push_cast;ring
  calc
   ∑ n∈Finset.Icc a b,(1:E)/(n:E)^2
     <= ∑ n∈Finset.Icc a b,(1/((n:E)-1)-1/(n:E)):=sls q3
   _ = 1/((a:E)-1)-1/(b:E):=q2 b hab
   _ <= 1/((a:E)-1):=by linarith [show (0:E)<=1/(b:E) by positivity]
 ·
  have q7:Finset.Icc a b=∅:=Finset.Icc_eq_empty hab;rw [q7,Finset.sum_empty];positivity
lemma B3 (a b:ℕ) (ha:2<=a) :
  ∑ n∈Finset.Icc a b,(1:E)/(n:E)^3<=1/((a:E)-1)^2:=by
 have q0:(0:E) < (a:E)-1:=by
  have:(2:E)<=(a:E):=by exact_mod_cast ha
  linarith
 calc
  ∑ n∈Finset.Icc a b,(1:E)/(n:E)^3
    <= ∑ n∈Finset.Icc a b,(1/((a:E)-1))*((1:E)/(n:E)^2):=by
   apply sls;intro n hn;have q2:(a:E)<=(n:E):=by exact_mod_cast (mfc.mp hn).1
   have q1:(0:E) < (n:E):=by linarith
   have h1:(1:E)/(n:E)<=1/((a:E)-1) :=dll (by norm_num) q0 (by linarith);have h2:(1:E)/(n:E)^3=(1/(n:E))*(1/(n:E)^2):=by ring
   rw [h2];exact mlr h1 (by positivity)
  _ = (1/((a:E)-1))*∑ n∈Finset.Icc a b,(1:E)/(n:E)^2:=(mul_sum _ _ _).symm
  _ <= (1/((a:E)-1))*(1/((a:E)-1)) :=mll (S8 a b ha) (by positivity)
  _ = 1/((a:E)-1)^2:=by rw [one_div_mul_one_div,sq]
noncomputable def L3 (N H:ℕ):Finset ℕ :=(Finset.Ico (N/2) N).filter (fun v=>∀ j∈Finset.Ioo 0 H,¬ Squarefree (v+j))
noncomputable def D3 (N H P₁:ℕ):Finset ℕ := (Finset.Ico (N/2) N).filter (fun v =>
  ∃ j∈Finset.Ioo 0 H,∃ p,P₁<=p/\Nat.Prime p/\p^2∣v+j)
lemma H4 {N H P₁:ℕ} (hP₁:2<=P₁) (hHN:H<=N) :
  ((D3 N H P₁).card:E)<=4*(N:E)*(H:E)/(P₁:E):=by
 let cover:Finset ℕ:=(Finset.Icc P₁ (2*N)).biUnion (fun p =>
  (Finset.Icc 1 (2*N/p^2)).biUnion (fun m =>
   (Finset.Ioo 0 H).image (fun j=>p^2*m-j)))
 have hsub:D3 N H P₁⊆cover:=by
  intro v hv;rcases mf.mp hv with ⟨hv_ico,j,hj_ioo,p,hp_ge,hp_pr,m,hm⟩;have w0:v < N:=(mfo.mp hv_ico).2;have q5:=mfi.mp hj_ioo
  have q2:p^2<=2*N:=by
   have q0:1<=m:=by
    by_contra h0;push Not at h0
    have hm0:m=0:=Nat.lt_one_iff.mp h0;rw [hm0,mul_zero] at hm;omega
   have h1:p^2<=p^2*m:=Nat.le_mul_of_pos_right _ q0;omega
  have q6:p<=2*N:=ltr (Nat.le_self_pow (by norm_num) p) q2
  have q0:1<=m:=by
   by_contra h0;push Not at h0
   have hm0:m=0:=Nat.lt_one_iff.mp h0;rw [hm0,mul_zero] at hm;omega
  have q7:m<=2*N/p^2 :=Nat.le_div_iff_mul_le (pow_pos hp_pr.pos 2) |>.mpr (by rw [mul_comm];omega)
  refine mbu.mpr ⟨p,mfc.mpr ⟨hp_ge,q6⟩,mbu.mpr ⟨m,mfc.mpr ⟨q0,q7⟩,mim.mpr ⟨j,hj_ioo,by omega⟩⟩⟩
 have q1:(D3 N H P₁).card <= ∑ p∈Finset.Icc P₁ (2*N),(2*N/p^2)*H:=by
  calc
   (D3 N H P₁).card<=cover.card:=clc hsub
   _ <= ∑ p∈Finset.Icc P₁ (2*N),((Finset.Icc 1 (2*N/p^2)).biUnion (fun m =>
       (Finset.Ioo 0 H).image (fun j=>p^2*m-j))).card:=card_biUnion_le
   _ <= ∑ p∈Finset.Icc P₁ (2*N),(2*N/p^2)*H:=by
    apply sls;intro p _
    calc
     _ <= ∑ m∈Finset.Icc 1 (2*N/p^2),((Finset.Ioo 0 H).image (fun j=>p^2*m-j)).card:=card_biUnion_le
     _ <= ∑ _m∈Finset.Icc 1 (2*N/p^2),H:=by
      apply sls;intro m _
      calc
       ((Finset.Ioo 0 H).image (fun j=>p^2*m-j)).card
         <= (Finset.Ioo 0 H).card:=card_image_le
       _ = H-1:=Nat.card_Ioo 0 H
       _ <= H:=Nat.sub_le H 1
     _ = (2*N/p^2)*H:=by rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
 have q8:((D3 N H P₁).card:E) <= ∑ p∈Finset.Icc P₁ (2*N),(((2*N/p^2:ℕ):E)*(H:E)):=by
  have:((D3 N H P₁).card:E) <= ((∑ p∈Finset.Icc P₁ (2*N),(2*N/p^2)*H:ℕ):E):=by exact_mod_cast q1
  simpa [Nat.cast_sum,Nat.cast_mul] using this
 have hP₁R:(2:E)<=(P₁:E):=by exact_mod_cast hP₁
 have hP₁_pos:(0:E) < (P₁:E):=by linarith
 have q3:1/((P₁:E)-1)<=2/(P₁:E):=by rw [div_le_div_iff₀ (by linarith) hP₁_pos];linarith
 calc
  ((D3 N H P₁).card:E)
    <= ∑ p∈Finset.Icc P₁ (2*N),(2*(N:E)*(H:E)*((1:E)/(p:E)^2)):=by
   refine q8.trans (sls (fun p hp=>?_));have q4:(0:E) < (p:E):=by exact_mod_cast (show 0 < p by have:=(mfc.mp hp).1;omega)
   have q9:((2*N/p^2:ℕ):E)<=(2*(N:E))/(p:E)^2:=by
    rw [le_div_iff₀ (pow_pos q4 2)];exact_mod_cast Nat.div_mul_le_self (2*N) (p^2)
   calc
    ((2*N/p^2:ℕ):E)*(H:E)
      <= (2*(N:E)/(p:E)^2)*(H:E) :=
     mlr q9 (ncn H)
    _ = 2*(N:E)*(H:E)*((1:E)/(p:E)^2):=by ring
  _ = 2*(N:E)*(H:E)*∑ p∈Finset.Icc P₁ (2*N),(1:E)/(p:E)^2 :=(mul_sum _ _ _).symm
  _ <= 2*(N:E)*(H:E)*(1/((P₁:E)-1)) :=mll (S8 P₁ (2*N) hP₁) (by positivity)
  _ <= 2*(N:E)*(H:E)*(2/(P₁:E)) :=mll q3 (by positivity)
  _ = 4*(N:E)*(H:E)/(P₁:E):=by ring
noncomputable def D4 (N H P L₀:ℕ):Finset ℕ := (Finset.Ico (N/2) N).filter (fun v =>
  L₀<=((Finset.Ioo 0 H).filter (fun j =>
   ∃ p∈Finset.Ico P (2*P),Nat.Prime p/\p^2∣v+j)).card)
set_option maxHeartbeats 800000 in
lemma R9 {N H P L₀ D D':ℕ}
  (_hN:1<=N) (hH:1<=H) (hHN:H<=N) (hP_sq:H<=P^2)
  (hL₀:10<=L₀) (hD:2<=D) (hD':2<=D')
  (hD_big:8*(H:E)^3/(D:E)^2<=(L₀:E)^3/8)
  (hD'_big:4*(L₀:E)*(H:E)^2/(D':E)<=(L₀:E)^3/8) :
  ((D4 N H P L₀).card:E) <= 4*(H:E)/(L₀:E)^3*(D0 N H P D D':E):=by
 let B:=D4 N H P L₀
 let Jv:ℕ->Finset ℕ:=fun v =>
  (Finset.Ioo 0 H).filter (fun j=>∃ p∈Finset.Ico P (2*P),Nat.Prime p/\p^2∣v+j)
 have z1:∀ v∈B,∃ A⊆Jv v,A.card=L₀:=fun v hv =>
  Finset.exists_subset_card_eq (mf.mp hv).2
 let Av:ℕ->Finset ℕ:=fun v=>if h:v∈B then Classical.choose (z1 v h) else ∅;have q0:∀ v∈B,Av v⊆Jv v:=fun v hv=>by simp only [Av,hv,↓reduceDIte];exact (Classical.choose_spec (z1 v hv)).1
 have w7:∀ v∈B,(Av v).card=L₀:=fun v hv=>by simp only [Av,hv,↓reduceDIte];exact (Classical.choose_spec (z1 v hv)).2
 let minP:ℕ->ℕ:=fun n =>
  let S:=(Finset.Ico P (2*P)).filter (fun p=>Nat.Prime p/\p^2∣n)
  if h:S.Nonempty then S.min' h else 0
 have q3:∀ n,(∃ p∈Finset.Ico P (2*P),Nat.Prime p/\p^2∣n) -> D8 P (minP n) n:=by
  intro n hex;let S:=(Finset.Ico P (2*P)).filter (fun p=>Nat.Prime p/\p^2∣n)
  have hne:S.Nonempty:=by
    rcases hex with ⟨p,hp1,hp2,hp3⟩;exact ⟨p,mf.mpr ⟨hp1,hp2,hp3⟩⟩
  have heq:minP n=S.min' hne:=dif_pos hne;rw [heq];have z0:=mf.mp (Finset.min'_mem S hne);refine ⟨z0.1,z0.2.1,z0.2.2,?_⟩;intro q hq1 hq2 hq3;exact min'_le S q (mf.mpr ⟨hq1,hq2,hq3⟩)
 let qOf:ℕ->ℕ:=fun n=>n/(minP n)^2
 have q7:∀ v∈B,∀ j1∈Av v,∀ j2∈Av v,j1≠j2->minP (v+j1)≠minP (v+j2):=by
  intro v hv j1 hj1 j2 hj2 hne heq;have hm1:=q3 (v+j1) (mf.mp (q0 v hv hj1)).2;have hm2:=q3 (v+j2) (mf.mp (q0 v hv hj2)).2;have o2:P<=minP (v+j1):=(mfo.mp hm1.1).1
  have o1:H<=(minP (v+j1))^2:=hP_sq.trans (Nat.pow_le_pow_left o2 2);have hd1:(minP (v+j1))^2∣v+j1:=hm1.2.2.1;have hd2:(minP (v+j1))^2∣v+j2:=heq ▸ hm2.2.2.1;have q5:=mfi.mp (mf.mp (q0 v hv hj1)).1
  have q4:=mfi.mp (mf.mp (q0 v hv hj2)).1;rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
    have hsub:(minP (v+j1))^2∣j2-j1:=by
     have:v+j2=(v+j1)+(j2-j1):=by omega
     exact (Nat.dvd_add_right hd1).mp (this ▸ hd2)
    have hle:=Nat.le_of_dvd (by omega) hsub;omega
  ·
    have hsub:(minP (v+j1))^2∣j1-j2:=by
     have:v+j1=(v+j2)+(j1-j2):=by omega
     exact (Nat.dvd_add_right hd2).mp (this ▸ hd1)
    have hle:=Nat.le_of_dvd (by omega) hsub;omega
 let Triples:ℕ->Finset (ℕ × ℕ × ℕ):=fun v =>
  (Av v×ˢAv v×ˢAv v).filter (fun x=>x.1≠x.2.1/\x.1≠x.2.2/\x.2.1≠x.2.2)
 let Good:ℕ->Finset (ℕ × ℕ × ℕ):=fun v =>
  (Triples v).filter (fun x =>
    Nat.gcd (Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))) (qOf (v+x.2.2))<=D /\
    Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))<=D')
 have v9:∀ v∈B,(L₀:E)^3/4<=((Good v).card:E):=by
  intro v hv
  have w3:(Triples v).card=L₀*(L₀-1)*(L₀-2):=by
    have h1:(Triples v).card=∑ a∈Av v,∑ b∈(Av v).erase a,(((Av v).erase a).erase b).card:=by
     let F1:ℕ->Finset (ℕ × ℕ × ℕ):=fun a =>
      ((Av v).erase a).biUnion (fun b=>(((Av v).erase a).erase b).image (fun c=>(a,b,c)))
     have heq:Triples v=(Av v).biUnion F1:=by
      ext ⟨a,b,c⟩;simp only [Triples,F1,mf,mpd,mbu,mem_erase,mim,Prod.mk.injEq];constructor
      ·
       rintro ⟨⟨ha,hb,hc⟩,hab,hac,hbc⟩;exact ⟨a,ha,b,⟨hab.symm,hb⟩,c,⟨hbc.symm,hac.symm,hc⟩,rfl,rfl,rfl⟩
      ·
       rintro ⟨a',ha',b',⟨hba',hb'⟩,c',⟨hcb',hca',hc'⟩,rfl,rfl,rfl⟩;exact ⟨⟨ha',hb',hc'⟩,hba'.symm,hca'.symm,hcb'.symm⟩
     rw [heq,card_biUnion]
     ·
      apply sum_congr rfl;intro a _;rw [card_biUnion]
      ·
       apply sum_congr rfl;intro b _;exact cii _ (fun c1 c2 h=>by simpa using h)
      ·
       intro b1 _ b2 _ hne;dsimp only [Function.onFun];rw [djl];intro x hx1 hx2;rcases mim.mp hx1 with ⟨c1,_,rfl⟩;rcases mim.mp hx2 with ⟨c2,_,h⟩;exact hne (congrArg (fun p=>p.2.1) h).symm
     ·
      intro a1 _ a2 _ hne;dsimp only [Function.onFun];rw [djl];intro x hx1 hx2;rcases mbu.mp hx1 with ⟨b1,_,h1⟩;rcases mim.mp h1 with ⟨c1,_,rfl⟩;rcases mbu.mp hx2 with ⟨b2,_,h2⟩
      rcases mim.mp h2 with ⟨c2,_,h⟩;exact hne (congrArg Prod.fst h).symm
    rw [h1];have w8:=w7 v hv
    calc
     ∑ a∈Av v,∑ b∈(Av v).erase a,(((Av v).erase a).erase b).card
       = ∑ a∈Av v,∑ _b∈(Av v).erase a,(L₀-2):=by
      apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb;rw [card_erase_of_mem hb,card_erase_of_mem ha,w8];omega
     _ = ∑ a∈Av v,(L₀-1)*(L₀-2):=by
      apply sum_congr rfl;intro a ha;rw [sum_const,smul_eq_mul,card_erase_of_mem ha,w8]
     _ = L₀*((L₀-1)*(L₀-2)):=by rw [sum_const,smul_eq_mul,w8]
     _ = L₀*(L₀-1)*(L₀-2):=by ring
  have u8:(L₀:E)^3/2<=((Triples v).card:E):=by
    have hL₀R:(10:E)<=(L₀:E):=by exact_mod_cast hL₀
    have o3:((Triples v).card:E)=(L₀:E)*((L₀:E)-1)*((L₀:E)-2):=by
     rw [w3];push_cast [Nat.cast_sub (by omega:1<=L₀),Nat.cast_sub (by omega:2<=L₀)];ring
    rw [o3];nlinarith [sq_nonneg ((L₀:E)-5)]
  let Bad1:=(Triples v).filter (fun x =>
    D < Nat.gcd (Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))) (qOf (v+x.2.2)))
  have o5:(Bad1.card:E)<=(L₀:E)^3/8:=by
    let Md:ℕ->Finset ℕ:=fun d=>(Finset.Ioo 0 H).filter (fun j=>d∣v+j)
    have z8:Bad1⊆(Finset.Icc (D+1) H).biUnion (fun d=>Md d×ˢMd d×ˢMd d):=by
     intro x hx;rcases mf.mp hx with ⟨hxT,hgtD⟩;rcases mf.mp hxT with ⟨hxP,h12,_,_⟩;have hx1:=(mpd.mp hxP).1;have hx2:=(mpd.mp (mpd.mp hxP).2).1;have hx3:=(mpd.mp (mpd.mp hxP).2).2
     set d:=Nat.gcd (Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))) (qOf (v+x.2.2))
     have q6:∀ j∈Av v,qOf (v+j)∣v+j:=by
      intro j hj;have hm:=q3 (v+j) (mf.mp (q0 v hv hj)).2;exact ⟨(minP (v+j))^2,(Nat.mul_div_cancel' hm.2.2.1).symm.trans (mul_comm _ _)⟩
     have hd1:d∣v+x.1 :=((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (q6 x.1 hx1);have hd2:d∣v+x.2.1 :=((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)).trans (q6 x.2.1 hx2)
     have hd3:d∣v+x.2.2 :=(Nat.gcd_dvd_right _ _).trans (q6 x.2.2 hx3);have q5:=(mf.mp (q0 v hv hx1)).1;have q4:=(mf.mp (q0 v hv hx2)).1;have u0:=(mf.mp (q0 v hv hx3)).1
     have w5:d<=H:=by
      have hb1:=mfi.mp q5;have hb2:=mfi.mp q4;rcases lt_or_gt_of_ne h12 with hlt | hgt
      ·
       have hsub:d∣x.2.1-x.1:=by
         have:v+x.2.1=(v+x.1)+(x.2.1-x.1):=by omega
         exact (Nat.dvd_add_right hd1).mp (this ▸ hd2)
       exact ltr (Nat.le_of_dvd (by omega) hsub) (by omega)
      ·
       have hsub:d∣x.1-x.2.1:=by
         have:v+x.1=(v+x.2.1)+(x.1-x.2.1):=by omega
         exact (Nat.dvd_add_right hd2).mp (this ▸ hd1)
       exact ltr (Nat.le_of_dvd (by omega) hsub) (by omega)
     refine mbu.mpr ⟨d,mfc.mpr ⟨by omega,w5⟩,mpd.mpr ⟨mf.mpr ⟨q5,hd1⟩,mpd.mpr ⟨mf.mpr ⟨q4,hd2⟩,mf.mpr ⟨u0,hd3⟩⟩⟩⟩
    have z3:(Bad1.card:E)<=∑ d∈Finset.Icc (D+1) H,((Md d).card:E)^3:=by
     have w9:Bad1.card<=∑ d∈Finset.Icc (D+1) H,(Md d).card^3:=by
      calc
       Bad1.card<=((Finset.Icc (D+1) H).biUnion (fun d=>Md d×ˢMd d×ˢMd d)).card :=clc z8
       _ <= ∑ d∈Finset.Icc (D+1) H,(Md d×ˢMd d×ˢMd d).card:=card_biUnion_le
       _ = ∑ d∈Finset.Icc (D+1) H,(Md d).card^3:=by
         apply sum_congr rfl;intro d _;simp only [card_product];ring
     have:(Bad1.card:E)<=((∑ d∈Finset.Icc (D+1) H,(Md d).card^3:ℕ):E):=by exact_mod_cast w9
     simpa [Nat.cast_sum,Nat.cast_pow] using this
    calc
     (Bad1.card:E)<=∑ d∈Finset.Icc (D+1) H,(8*(H:E)^3*((1:E)/(d:E)^3)):=by
      refine z3.trans (sls (fun d hd=>?_));have q8:=mfc.mp hd;have w0:0 < d:=by omega
      have hMd:=S6 v H d w0;have w6:(0:E) < (d:E):=by exact_mod_cast w0
      have o6:(1:E)<=(H:E)/(d:E):=(one_le_div w6).mpr (by exact_mod_cast q8.2)
      have z5:((Md d).card:E)<=2*(H:E)/(d:E):=by
       have:2*(H:E)/(d:E)=2*((H:E)/(d:E)):=by ring
       linarith
      calc
       ((Md d).card:E)^3<=(2*(H:E)/(d:E))^3 :=pow_le_pow_left₀ (ncn _) z5 3
       _ = 8*(H:E)^3*((1:E)/(d:E)^3):=by ring
     _ = 8*(H:E)^3*∑ d∈Finset.Icc (D+1) H,(1:E)/(d:E)^3 :=(mul_sum _ _ _).symm
     _ <= 8*(H:E)^3*(1/(((D+1:ℕ):E)-1)^2) :=mll (B3 (D+1) H (by omega)) (by positivity)
     _ = 8*(H:E)^3/(D:E)^2:=by push_cast;ring
     _ <= (L₀:E)^3/8:=hD_big
  let Bad2:=(Triples v).filter (fun x=>D' < Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1)))
  have o4:(Bad2.card:E)<=(L₀:E)^3/8:=by
    let Md:ℕ->Finset ℕ:=fun d=>(Finset.Ioo 0 H).filter (fun j=>d∣v+j)
    have z7:Bad2⊆(Finset.Icc (D'+1) H).biUnion (fun d=>Md d×ˢMd d×ˢAv v):=by
     intro x hx;rcases mf.mp hx with ⟨hxT,hgtD'⟩;rcases mf.mp hxT with ⟨hxP,h12,_,_⟩;have hx1:=(mpd.mp hxP).1;have hx2:=(mpd.mp (mpd.mp hxP).2).1;have hx3:=(mpd.mp (mpd.mp hxP).2).2
     set d:=Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))
     have q6:∀ j∈Av v,qOf (v+j)∣v+j:=by
      intro j hj;have hm:=q3 (v+j) (mf.mp (q0 v hv hj)).2;exact ⟨(minP (v+j))^2,(Nat.mul_div_cancel' hm.2.2.1).symm.trans (mul_comm _ _)⟩
     have hd1:d∣v+x.1:=(Nat.gcd_dvd_left _ _).trans (q6 x.1 hx1);have hd2:d∣v+x.2.1:=(Nat.gcd_dvd_right _ _).trans (q6 x.2.1 hx2);have q5:=(mf.mp (q0 v hv hx1)).1;have q4:=(mf.mp (q0 v hv hx2)).1
     have w5:d<=H:=by
      have hb1:=mfi.mp q5;have hb2:=mfi.mp q4;rcases lt_or_gt_of_ne h12 with hlt | hgt
      ·
       have hsub:d∣x.2.1-x.1:=by
         have:v+x.2.1=(v+x.1)+(x.2.1-x.1):=by omega
         exact (Nat.dvd_add_right hd1).mp (this ▸ hd2)
       exact ltr (Nat.le_of_dvd (by omega) hsub) (by omega)
      ·
       have hsub:d∣x.1-x.2.1:=by
         have:v+x.1=(v+x.2.1)+(x.1-x.2.1):=by omega
         exact (Nat.dvd_add_right hd2).mp (this ▸ hd1)
       exact ltr (Nat.le_of_dvd (by omega) hsub) (by omega)
     refine mbu.mpr ⟨d,mfc.mpr ⟨by omega,w5⟩,mpd.mpr ⟨mf.mpr ⟨q5,hd1⟩,mpd.mpr ⟨mf.mpr ⟨q4,hd2⟩,hx3⟩⟩⟩
    have z2:(Bad2.card:E)<=∑ d∈Finset.Icc (D'+1) H,((Md d).card:E)^2*(L₀:E):=by
     have w9:Bad2.card<=∑ d∈Finset.Icc (D'+1) H,(Md d).card^2*L₀:=by
      calc
       Bad2.card<=((Finset.Icc (D'+1) H).biUnion (fun d=>Md d×ˢMd d×ˢAv v)).card :=clc z7
       _ <= ∑ d∈Finset.Icc (D'+1) H,(Md d×ˢMd d×ˢAv v).card:=card_biUnion_le
       _ = ∑ d∈Finset.Icc (D'+1) H,(Md d).card^2*L₀:=by
         apply sum_congr rfl;intro d _;simp only [card_product,w7 v hv];ring
     have:(Bad2.card:E)<=((∑ d∈Finset.Icc (D'+1) H,(Md d).card^2*L₀:ℕ):E):=by exact_mod_cast w9
     simpa [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using this
    calc
     (Bad2.card:E)<=∑ d∈Finset.Icc (D'+1) H,(4*(L₀:E)*(H:E)^2*((1:E)/(d:E)^2)):=by
      refine z2.trans (sls (fun d hd=>?_));have q8:=mfc.mp hd;have w0:0 < d:=by omega
      have hMd:=S6 v H d w0;have w6:(0:E) < (d:E):=by exact_mod_cast w0
      have o6:(1:E)<=(H:E)/(d:E):=(one_le_div w6).mpr (by exact_mod_cast q8.2)
      have z5:((Md d).card:E)<=2*(H:E)/(d:E):=by
       have:2*(H:E)/(d:E)=2*((H:E)/(d:E)):=by ring
       linarith
      calc
       ((Md d).card:E)^2*(L₀:E)<=(2*(H:E)/(d:E))^2*(L₀:E) :=mlr (pow_le_pow_left₀ (ncn _) z5 2) (ncn L₀)
       _ = 4*(L₀:E)*(H:E)^2*((1:E)/(d:E)^2):=by ring
     _ = 4*(L₀:E)*(H:E)^2*∑ d∈Finset.Icc (D'+1) H,(1:E)/(d:E)^2 :=(mul_sum _ _ _).symm
     _ <= 4*(L₀:E)*(H:E)^2*(1/(((D'+1:ℕ):E)-1)) :=mll (S8 (D'+1) H (by omega)) (by positivity)
     _ = 4*(L₀:E)*(H:E)^2/(D':E):=by push_cast;ring
     _ <= (L₀:E)^3/8:=hD'_big
  have e1:Triples v⊆Good v∪(Bad1∪Bad2):=by
    intro x hx
    by_cases h1:Nat.gcd (Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))) (qOf (v+x.2.2))<=D
    ·
     by_cases h2:Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))<=D'
     · exact Finset.mem_union_left _ (mf.mpr ⟨hx,h1,h2⟩)
     · exact Finset.mem_union_right _ (Finset.mem_union_right _ (mf.mpr ⟨hx,by omega⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mf.mpr ⟨hx,by omega⟩))
  have v0:(Triples v).card<=(Good v).card+Bad1.card+Bad2.card:=by
    calc
     (Triples v).card<=(Good v∪(Bad1∪Bad2)).card:=clc e1
     _ <= (Good v).card+(Bad1∪Bad2).card:=Finset.card_union_le _ _
     _ <= (Good v).card+(Bad1.card+Bad2.card):=Nat.add_le_add_left (Finset.card_union_le _ _) _
     _ = (Good v).card+Bad1.card+Bad2.card:=by omega
  have z6:((Triples v).card:E)<=((Good v).card:E)+(Bad1.card:E)+(Bad2.card:E):=by exact_mod_cast v0
  linarith
 let Pairs:Finset (ℕ × (ℕ × ℕ × ℕ)):=B.biUnion (fun v=>(Good v).image (fun x=>(v,x)))
 have v4:(B.card:E)*((L₀:E)^3/4)<=(Pairs.card:E):=by
  have v6:Pairs.card=∑ v∈B,(Good v).card:=by
    rw [card_biUnion]
    ·
     apply sum_congr rfl;intro v _;exact cii _ (fun a b h=>by simpa using h)
    ·
     intro v1 _ v2 _ hne;dsimp only [Function.onFun];rw [djl];intro p hp1 hp2;rcases mim.mp hp1 with ⟨x1,_,rfl⟩;rcases mim.mp hp2 with ⟨x2,_,h⟩;exact hne (congrArg Prod.fst h).symm
  rw [v6,Nat.cast_sum]
  calc
    (B.card:E)*((L₀:E)^3/4)=∑ _v∈B,((L₀:E)^3/4):=by simp
    _ <= ∑ v∈B,((Good v).card:E):=sls v9
 let AllSext:Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=(T6 P).biUnion (fun t=>(T2 N H P D D' t).image (fun q=>(t,q)))
 have w4:AllSext.card=D0 N H P D D':=by
  unfold D0;rw [card_biUnion]
  ·
    apply sum_congr rfl;intro t _;exact cii _ (fun a b h=>by simpa using h)
  ·
    intro t1 _ t2 _ hne;dsimp only [Function.onFun];rw [djl];intro w hw1 hw2;rcases mim.mp hw1 with ⟨q1,_,rfl⟩;rcases mim.mp hw2 with ⟨q2,_,h⟩;exact hne (congrArg Prod.fst h).symm
 let Φ:(ℕ × (ℕ × ℕ × ℕ))->((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)):=fun vx =>
  let v:=vx.1;let x:=vx.2
  ((minP (v+x.1),minP (v+x.2.1),minP (v+x.2.2)),(qOf (v+x.1),qOf (v+x.2.1),qOf (v+x.2.2)))
 have hΦ_mem:∀ vx∈Pairs,Φ vx∈AllSext:=by
  intro vx hvx;rcases mbu.mp hvx with ⟨v,hvB,hximg⟩;rcases mim.mp hximg with ⟨x,hxGood,rfl⟩;rcases mf.mp hxGood with ⟨hxT,hgcd3,hgcd2⟩;rcases mf.mp hxT with ⟨hxP,h12,h13,h23⟩;have hx1:=(mpd.mp hxP).1
  have hx2:=(mpd.mp (mpd.mp hxP).2).1;have hx3:=(mpd.mp (mpd.mp hxP).2).2;have hm1:=q3 (v+x.1) (mf.mp (q0 v hvB hx1)).2;have hm2:=q3 (v+x.2.1) (mf.mp (q0 v hvB hx2)).2
  have hm3:=q3 (v+x.2.2) (mf.mp (q0 v hvB hx3)).2;have o9:=q7 v hvB x.1 hx1 x.2.1 hx2 h12;have o8:=q7 v hvB x.1 hx1 x.2.2 hx3 h13;have o7:=q7 v hvB x.2.1 hx2 x.2.2 hx3 h23
  have u9:(minP (v+x.1),minP (v+x.2.1),minP (v+x.2.2))∈T6 P := mf.mpr ⟨mpd.mpr ⟨hm1.1,mpd.mpr ⟨hm2.1,hm3.1⟩⟩,hm1.2.1,hm2.2.1,hm3.2.1,o9,o8,o7⟩;refine mbu.mpr ⟨_,u9,mim.mpr ⟨_,?_,rfl⟩⟩
  have e2:v < N:=(mfo.mp (mf.mp hvB).1).2;have hj1:=mfi.mp (mf.mp (q0 v hvB hx1)).1;have hj2:=mfi.mp (mf.mp (q0 v hvB hx2)).1
  have hj3:=mfi.mp (mf.mp (q0 v hvB hx3)).1;have u4:(minP (v+x.1))^2*qOf (v+x.1)=v+x.1:=Nat.mul_div_cancel' hm1.2.2.1;have u3:(minP (v+x.2.1))^2*qOf (v+x.2.1)=v+x.2.1:=Nat.mul_div_cancel' hm2.2.2.1
  have u2:(minP (v+x.2.2))^2*qOf (v+x.2.2)=v+x.2.2:=Nat.mul_div_cancel' hm3.2.2.1
  have q9:∀ (p q j:ℕ),P<=p->0 < j->j < H->p^2*q=v+j -> q∈Finset.Icc 1 (2*N/P^2):=by
    intro p q j hp hj0 hjH heq
    have hq1:1<=q:=by
     by_contra h0;push Not at h0
     have hq0:q=0:=Nat.lt_one_iff.mp h0;rw [hq0,mul_zero] at heq;omega
    have u5:0 < P^2:=by omega
    have z4:P^2*q<=2*N:=by
     have h1:P^2*q<=p^2*q:=Nat.mul_le_mul_right q (Nat.pow_le_pow_left hp 2);omega
    have z9:q<=2*N/P^2:=(Nat.le_div_iff_mul_le u5).mpr (by rw [mul_comm];exact z4);exact mfc.mpr ⟨hq1,z9⟩
  unfold T2;simp only [mf,mpd]
  refine ⟨⟨q9 _ _ _ (mfo.mp hm1.1).1 hj1.1 hj1.2 u4,q9 _ _ _ (mfo.mp hm2.1).1 hj2.1 hj2.2 u3,q9 _ _ _ (mfo.mp hm3.1).1 hj3.1 hj3.2 u2⟩,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,hgcd3,hgcd2⟩
  ·
    have h1:((minP (v+x.1):ℤ)^2*(qOf (v+x.1):ℤ))=(v:ℤ)+(x.1:ℤ):=by exact_mod_cast u4
    have h3:((minP (v+x.2.2):ℤ)^2*(qOf (v+x.2.2):ℤ))=(v:ℤ)+(x.2.2:ℤ):=by exact_mod_cast u2
    rw [h1,h3,abs_lt];omega
  ·
    have h2:((minP (v+x.2.1):ℤ)^2*(qOf (v+x.2.1):ℤ))=(v:ℤ)+(x.2.1:ℤ):=by exact_mod_cast u3
    have h3:((minP (v+x.2.2):ℤ)^2*(qOf (v+x.2.2):ℤ))=(v:ℤ)+(x.2.2:ℤ):=by exact_mod_cast u2
    rw [h2,h3,abs_lt];omega
  ·
    have h1:((minP (v+x.1):ℤ)^2*(qOf (v+x.1):ℤ))=(v:ℤ)+(x.1:ℤ):=by exact_mod_cast u4
    have h2:((minP (v+x.2.1):ℤ)^2*(qOf (v+x.2.1):ℤ))=(v:ℤ)+(x.2.1:ℤ):=by exact_mod_cast u3
    rw [h1,h2,abs_lt];omega
  · rwa [u4]
  · rwa [u3]
  · rwa [u2]
 have u1:∀ w∈AllSext,(Pairs.filter (fun vx=>Φ vx=w)).card<=H:=by
  intro w _;let F:=Pairs.filter (fun vx=>Φ vx=w)
  have e0:Set.InjOn (fun vx:ℕ × (ℕ × ℕ × ℕ)=>vx.2.1) F:=by
    intro a ha b hb heq;have u7:=mf.mp ha;have u6:=mf.mp hb;have hΦeq:Φ a=Φ b:=u7.2.trans u6.2.symm
    have extract_eq:∀ vx∈Pairs,(minP (vx.1+vx.2.1))^2*qOf (vx.1+vx.2.1)=vx.1+vx.2.1 /\ (minP (vx.1+vx.2.2.1))^2*qOf (vx.1+vx.2.2.1)=vx.1+vx.2.2.1 /\ (minP (vx.1+vx.2.2.2))^2*qOf (vx.1+vx.2.2.2)=vx.1+vx.2.2.2:=by
     intro vx hvx;rcases mbu.mp hvx with ⟨v,hvB,hximg⟩;rcases mim.mp hximg with ⟨x,hxGood,rfl⟩;have hxP:=(mf.mp (mf.mp hxGood).1).1;have hx1:=(mpd.mp hxP).1;have hx2:=(mpd.mp (mpd.mp hxP).2).1
     have hx3:=(mpd.mp (mpd.mp hxP).2).2;have hm1:=q3 (v+x.1) (mf.mp (q0 v hvB hx1)).2;have hm2:=q3 (v+x.2.1) (mf.mp (q0 v hvB hx2)).2
     have hm3:=q3 (v+x.2.2) (mf.mp (q0 v hvB hx3)).2;exact ⟨Nat.mul_div_cancel' hm1.2.2.1,Nat.mul_div_cancel' hm2.2.2.1,Nat.mul_div_cancel' hm3.2.2.1⟩
    have v8:=extract_eq a u7.1;have v7:=extract_eq b u6.1;dsimp only [Φ] at hΦeq;simp only [Prod.mk.injEq] at hΦeq;have h1:a.1+a.2.1=b.1+b.2.1:=by rw [← v8.1,← v7.1,hΦeq.1.1,hΦeq.2.1]
    have h2:a.1+a.2.2.1=b.1+b.2.2.1:=by rw [← v8.2.1,← v7.2.1,hΦeq.1.2.1,hΦeq.2.2.1]
    have h3:a.1+a.2.2.2=b.1+b.2.2.2:=by rw [← v8.2.2,← v7.2.2,hΦeq.1.2.2,hΦeq.2.2.2]
    dsimp only at heq;rcases a with ⟨va,xa1,xa2,xa3⟩;rcases b with ⟨vb,xb1,xb2,xb3⟩;simp only [Prod.mk.injEq] at h1 h2 h3 heq ⊢;omega
  have v5:F.image (fun vx=>vx.2.1)⊆Finset.Ioo 0 H:=by
    intro j hj;rcases mim.mp hj with ⟨vx,hvx,rfl⟩;rcases mbu.mp (mf.mp hvx).1 with ⟨v,hvB,hximg⟩;rcases mim.mp hximg with ⟨x,hxGood,rfl⟩;have hx1:=(mpd.mp (mf.mp (mf.mp hxGood).1).1).1
    exact (mf.mp (q0 v hvB hx1)).1
  calc
    F.card=(F.image (fun vx=>vx.2.1)).card:=(Finset.card_image_iff.mpr e0).symm
    _ <= (Finset.Ioo 0 H).card:=clc v5
    _ = H-1:=Nat.card_Ioo 0 H
    _ <= H:=Nat.sub_le H 1
 have v3:(Pairs.card:E)<=(D0 N H P D D':E)*(H:E):=by
  have o0:Pairs.card=∑ w∈AllSext,(Pairs.filter (fun vx=>Φ vx=w)).card:=by
    rw [← card_biUnion]
    ·
     congr 1;ext vx;simp only [mbu,mf];constructor
     · intro h;exact ⟨Φ vx,hΦ_mem vx h,h,rfl⟩
     · rintro ⟨_,_,h,_⟩;exact h
    ·
     intro w1 _ w2 _ hne;dsimp only [Function.onFun];rw [djl];intro vx h1 h2;exact hne ((mf.mp h1).2.symm.trans (mf.mp h2).2)
  have w9:Pairs.card<=AllSext.card*H:=by
    rw [o0]
    calc
     _ <= ∑ _w∈AllSext,H:=sls u1
     _ = AllSext.card*H:=by simp
  rw [w4] at w9;exact_mod_cast w9
 have e3:(B.card:E)*((L₀:E)^3/4)<=(D0 N H P D D':E)*(H:E) :=v4.trans v3;have hL₀_pos:(0:E) < (L₀:E):=by exact_mod_cast (show 0 < L₀ by omega)
 have h4:(B.card:E)*(L₀:E)^3<=4*(H:E)*(D0 N H P D D':E):=by linarith
 have e5:(B.card:E)<=(4*(H:E)*(D0 N H P D D':E))/(L₀:E)^3 :=(le_div_iff₀ (pow_pos hL₀_pos 3)).mpr h4;have e4:(4*(H:E)*(D0 N H P D D':E))/(L₀:E)^3 = 4*(H:E)/(L₀:E)^3*(D0 N H P D D':E):=by ring
 linarith
set_option maxHeartbeats 2500000 in
lemma C0 {r:E} (hr_lo:5/2<=r) (hr_hi:r < 8/3) :
  ∃ H₀:ℕ,64<=H₀/\∀ N H:ℕ,H₀<=H->4∣H -> (H:E) < (N:E)^(1/5+(8/3-r)/100) -> ((L3 N H).card:E)<=5*(N:E)/(H:E)^r:=by
 let ε:E:=(8/3-r)/100;have hε_pos:0 < ε:=by dsimp [ε];linarith
 have hε_le:ε<=1/600:=by dsimp [ε];linarith
 obtain ⟨H₁,hH₁_ge,hH₁_spec⟩ :=Q8 (C:=10^17) (α:=10*ε) (by positivity) (by positivity) 5;obtain ⟨H₂,hH₂_ge,hH₂_spec⟩ :=Q8 (C:=10^10) (α:=1/100) (by positivity) (by norm_num) 2;let H₀:ℕ:=max H₁ H₂
 refine ⟨H₀,by dsimp [H₀];omega,?_⟩;intro N H hH_ge h4H hH_lt_N;have q6:1000<=H:=by dsimp [H₀] at hH_ge;omega
 have q0:(0:E) < (H:E):=by exact_mod_cast (show 0 < H by omega)
 have q1:(1:E)<=(H:E):=by exact_mod_cast (show 1<=H by omega)
 have h10ε_le:10*ε<=1/60:=by linarith
 let LogH:E:=((Nat.log 2 H+1:ℕ):E);have z4:(1:E)<=LogH:=by dsimp [LogH];exact_mod_cast (Nat.succ_pos _)
 have j4:10^17*LogH^5<=(H:E)^(10*ε) :=hH₁_spec H (ltr (lml _ _) hH_ge);have j3:10^10*LogH^2<=(H:E)^(1/100:E) :=hH₂_spec H (ltr (lmr _ _) hH_ge)
 have q2:(0:E) < (N:E):=by
  by_contra hle;push Not at hle
  have hN0:N=0:=by
   have:(N:E)<=0:=hle
   have:N<=0:=by exact_mod_cast this
   omega
  rw [hN0,Nat.cast_zero,Real.zero_rpow (by positivity)] at hH_lt_N;linarith
 have u7:(1:E)<=(N:E):=by
  have:1<=N:=by
   by_contra h0;push Not at h0
   have hN0:N=0:=Nat.lt_one_iff.mp h0;rw [hN0,Nat.cast_zero] at q2;linarith
  exact_mod_cast this
 have w1:(H:E)^(5-25*ε)<=(N:E):=by
  have hrp:=rpl q0.le hH_lt_N.le (by linarith:(0:E)<=5-25*ε);rw [← rpm q2.le] at hrp;have v3:(1/5+ε)*(5-25*ε)<=1:=by nlinarith
  calc
   (H:E)^(5-25*ε)<=(N:E)^((1/5+ε)*(5-25*ε)):=hrp
   _ <= (N:E)^(1:E):=rpe u7 v3
   _ = (N:E):=rpow_one _
 have q7:(H:E)^4<=(N:E):=by
  calc
   (H:E)^4=(H:E)^(4:E):=(rpn _ 4).symm
   _ <= (H:E)^(5-25*ε):=rpe q1 (by linarith)
   _ <= (N:E):=w1
 have hHN:H<=N:=by
  have h1:(H:E)<=(H:E)^4:=by
   have:(H:E)^(1:E)<=(H:E)^((4:ℕ):E):=rpe q1 (by norm_num)
   rwa [rpow_one,rpn] at this
  exact_mod_cast (h1.trans q7)
 let P₁:ℕ:=⌈(H:E)^(r+1)⌉₊;have hP₁_lb:(H:E)^(r+1)<=(P₁:E):=Nat.le_ceil _
 have hP₁_ge2:2<=P₁:=by
  have h1:(2:E)<=(H:E)^(r+1):=by
   calc
    (2:E)<=(H:E):=by exact_mod_cast (show 2<=H by omega)
    _ = (H:E)^(1:E):=(rpow_one _).symm
    _ <= (H:E)^(r+1):=rpe q1 (by linarith)
  have:(2:E)<=(P₁:E):=h1.trans hP₁_lb
  exact_mod_cast this
 have hP₁_le_H4:P₁<=H^4:=by
  have h1:(H:E)^(r+1)<=(H:E)^4-1:=by
   have hH4:(H:E)^(r+1)<=(H:E)^(11/3:E) :=rpe q1 (by linarith)
   have e9:(2:E)<=(H:E)^(1/3:E):=by
    have:(2:E)^3<=(H:E):=by exact_mod_cast (show 8<=H by omega)
    have hrp:=rpl (by norm_num) this (by norm_num:(0:E)<=1/3);rw [← rpn (2:E) 3,← rpm (by norm_num)] at hrp;norm_num at hrp;exact hrp
   have o1:2*(H:E)^(11/3:E)<=(H:E)^4:=by
    calc
     2*(H:E)^(11/3:E)<=(H:E)^(1/3:E)*(H:E)^(11/3:E) :=mlr e9 (by positivity)
     _ = (H:E)^(4:E):=by rw [← rpa q0];norm_num
     _ = (H:E)^4:=rpn _ 4
   have o3:(1:E)<=(H:E)^(11/3:E):=one_le_rpow q1 (by norm_num);linarith
  have hlt:(P₁:E) < (H:E)^(r+1)+1:=Nat.ceil_lt_add_one (by positivity)
  have:(P₁:E)<=(H:E)^4:=by linarith
  exact_mod_cast this
 have z5:((D3 N H P₁).card:E)<=4*(N:E)/(H:E)^r:=by
  have h1:=H4 hP₁_ge2 hHN
  calc
   ((D3 N H P₁).card:E)<=4*(N:E)*(H:E)/(P₁:E):=h1
   _ <= 4*(N:E)*(H:E)/(H:E)^(r+1) :=dll (by positivity) (by positivity) hP₁_lb
   _ = 4*(N:E)/(H:E)^r:=by
    rw [rpa q0,rpow_one];field_simp [q0.ne',(rpow_pos_of_pos q0 r).ne']
 let P_of:ℕ->ℕ:=fun t=>(H/4)*2^t;let K_P:ℕ:=Nat.log 2 (4*P₁/H)+2;have q8:(0:E) < (K_P:E):=by dsimp [K_P];positivity
 have v6:(K_P:E)<=6*LogH:=by
  have h4P₁:4*P₁/H<=H^4:=by
   have h1:4*P₁<=4*H^4:=Nat.mul_le_mul_left 4 hP₁_le_H4
   have h2:4*H^4/H<=H^4:=by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have:4<=H:=by omega
    nlinarith [show H^4=H^3*H by ring]
   exact (Nat.div_le_div_right h1).trans h2
  have v2:Nat.log 2 (4*P₁/H)<=Nat.log 2 (H^4):=Nat.log_mono_right h4P₁
  have o2:Nat.log 2 (H^4)<=4*(Nat.log 2 H+1):=by
   have hlt:H < 2^(Nat.log 2 H+1):=Nat.lt_pow_succ_log_self (by norm_num) H
   have e8:H^4 < 2^(4*(Nat.log 2 H+1)):=by
    calc
     H^4 < (2^(Nat.log 2 H+1))^4:=Nat.pow_lt_pow_left hlt (by norm_num)
     _ = 2^((Nat.log 2 H+1)*4):=(pow_mul 2 _ 4).symm
     _ = 2^(4*(Nat.log 2 H+1)):=by ring_nf
   exact (Nat.log_lt_of_lt_pow (by positivity) e8).le
  have e7:K_P<=6*(Nat.log 2 H+1):=by dsimp [K_P];omega
  dsimp [LogH];exact_mod_cast e7
 let L₀:ℕ:=H/(16*K_P)
 have e2:32*(K_P:E)<=(H:E)/10:=by
  have h1:32*(K_P:E)<=192*LogH:=by linarith
  have h2:192*LogH<=10^10*LogH^2:=by nlinarith
  have h3:(H:E)^(1/100:E)<=(H:E)/10:=by
   have h10:(10:E)<=(H:E)^(99/100:E):=by
    have u0:(1000:E)<=(H:E):=by exact_mod_cast q6
    have:(10:E)^(1:E)<=(1000:E)^(99/100:E):=by
     have o8:(10:E)^3=1000:=by norm_num
     rw [← o8,← rpn (10:E) 3,← rpm (by norm_num)];exact rpe (by norm_num) (by norm_num)
    rw [rpow_one] at this;exact this.trans (rpl (by norm_num) u0 (by norm_num))
   rw [le_div_iff₀ (by norm_num)]
   calc
    (H:E)^(1/100:E)*10<=(H:E)^(1/100:E)*(H:E)^(99/100:E) :=mll h10 (by positivity)
    _ = (H:E):=by rw [← rpa q0];norm_num
  linarith
 have hL₀_ge10:10<=L₀:=by
  have h1:10*(16*K_P)<=H:=by
   have:(160:E)*(K_P:E)<=(H:E):=by linarith
   have r0:160*K_P<=H:=by exact_mod_cast this
   omega
  exact (Nat.le_div_iff_mul_le (by dsimp [K_P];omega)).mpr h1
 have hL₀_lb:(H:E)/(32*(K_P:E))<=(L₀:E):=by
  have h1:(H:E)/(16*(K_P:E))-1<=(L₀:E):=by
   have hlt:H < (16*K_P)*(L₀+1):=by
    have:=Nat.div_add_mod H (16*K_P)
    have:=Nat.mod_lt H (show 0 < 16*K_P by dsimp [K_P];omega)
    dsimp [L₀];nlinarith
   have k7:(H:E) < (16*(K_P:E))*((L₀:E)+1):=by exact_mod_cast hlt
   have k8:(H:E)/(16*(K_P:E)) < (L₀:E)+1 :=(div_lt_iff₀ (by positivity)).mpr (by linarith);linarith
  have h2:(1:E)<=(H:E)/(32*(K_P:E)) :=(one_le_div (by positivity)).mpr (by linarith);have h3:(H:E)/(16*(K_P:E))=2*((H:E)/(32*(K_P:E))):=by ring
  linarith
 have j2:L3 N H ⊆
   D3 N H P₁∪(rg K_P).biUnion (fun t=>D4 N H (P_of t) L₀):=by
  intro v hv;rcases mf.mp hv with ⟨hv_ico,hno_sq⟩
  by_cases hlg:v∈D3 N H P₁
  · exact Finset.mem_union_left _ hlg
  ·
   apply Finset.mem_union_right
   by_contra hnone
   simp only [mbu,mrg,D4,mf,not_exists,not_and,not_le] at hnone;let Jsmall:=(Finset.Ioo 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j)
   let Jdyad:ℕ->Finset ℕ:=fun t =>
    (Finset.Ioo 0 H).filter (fun j=>∃ p∈Finset.Ico (P_of t) (2*P_of t),Nat.Prime p/\p^2∣v+j)
   have w9:Finset.Ioo 0 H⊆Jsmall∪(rg K_P).biUnion Jdyad:=by
    intro j hj;have u3:=hno_sq j hj;rw [Nat.squarefree_iff_prime_squarefree] at u3
    push Not at u3
    obtain ⟨p,hp_pr,hp_dvd⟩:=u3;have q5:p^2∣v+j:=by simpa [sq] using hp_dvd
    have hp_lt_P₁:p < P₁:=by
     by_contra hge
     exact hlg (mf.mpr ⟨hv_ico,j,hj,p,by omega,hp_pr,q5⟩)
    by_cases hsm:p < H/4
    · exact Finset.mem_union_left _ (mf.mpr ⟨hj,p,hsm,hp_pr,q5⟩)
    ·
     apply Finset.mem_union_right;have v0:4*(H/4)=H:=Nat.mul_div_cancel' h4H;have e6:1<=p/(H/4):=Nat.div_pos (by omega) (by omega);let t:=Nat.log 2 (p/(H/4));have z8:2^t<=p/(H/4):=Nat.pow_log_le_self 2 (by omega)
     have z9:p/(H/4) < 2^(t+1):=Nat.lt_pow_succ_log_self (by norm_num) _
     have v5:P_of t<=p:=by
      dsimp [P_of];exact (Nat.mul_le_mul_left _ z8).trans (Nat.mul_div_le p (H/4))
     have w6:p < 2*P_of t:=by
      dsimp [P_of]
      have h1:p < (H/4)*(p/(H/4)+1):=by
       have:=Nat.div_add_mod p (H/4)
       have:=Nat.mod_lt p (show 0 < H/4 by omega)
       nlinarith
      have h2:p/(H/4)+1<=2^(t+1):=z9;have h3:(H/4)*2^(t+1)=2*((H/4)*2^t):=by rw [pow_succ];ring
      calc
       p < (H/4)*(p/(H/4)+1):=h1
       _ <= (H/4)*2^(t+1):=Nat.mul_le_mul_left _ h2
       _ = 2*((H/4)*2^t):=h3
     have z7:t < K_P:=by
      have v4:p/(H/4)<=4*P₁/H:=by
       rw [Nat.le_div_iff_mul_le (by omega)];have h1:(H/4)*(p/(H/4))<=p:=Nat.mul_div_le p (H/4)
       have h2:(p/(H/4))*H=4*((H/4)*(p/(H/4))):=by
        calc
         (p/(H/4))*H=(p/(H/4))*(4*(H/4)):=by rw [v0]
         _ = 4*((H/4)*(p/(H/4))):=by ring
       omega
      have v2:t<=Nat.log 2 (4*P₁/H):=Nat.log_mono_right v4;dsimp [K_P];omega
     exact mbu.mpr ⟨t,mrg.mpr z7,mf.mpr ⟨hj,p,mfo.mpr ⟨v5,w6⟩,hp_pr,q5⟩⟩
   have z3:((Finset.Ioo 0 H).card:E) <= (Jsmall.card:E)+∑ t∈rg K_P,((Jdyad t).card:E):=by
    have h1:(Finset.Ioo 0 H).card<=Jsmall.card+((rg K_P).biUnion Jdyad).card :=(clc w9).trans (Finset.card_union_le _ _)
    have h2:((rg K_P).biUnion Jdyad).card<=∑ t∈rg K_P,(Jdyad t).card :=card_biUnion_le;exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
   have z1:(Jsmall.card:E) < (3/4:E)*(H:E):=Q5 v H (by omega)
   have o6:∑ t∈rg K_P,((Jdyad t).card:E)<=(H:E)/16:=by
    have h1:∑ t∈rg K_P,(Jdyad t).card<=K_P*L₀:=by
     calc
      _ <= ∑ _t∈rg K_P,L₀:=sls (fun t ht =>
       (hnone t (mrg.mp ht) hv_ico).le)
      _ = K_P*L₀:=by simp
    have h2:K_P*L₀<=H/16:=by
     have:(16*K_P)*L₀<=H:=Nat.mul_div_le H (16*K_P)
     exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    have h3:((H/16:ℕ):E)<=(H:E)/16:=by rw [le_div_iff₀ (by norm_num)];exact_mod_cast Nat.div_mul_le_self H 16
    exact (by exact_mod_cast (h1.trans h2):_ <= ((H/16:ℕ):E)).trans h3
   have o9:((Finset.Ioo 0 H).card:E)=(H:E)-1:=by rw [Nat.card_Ioo,Nat.sub_zero,Nat.cast_sub (by omega:1<=H),Nat.cast_one]
   have e0:(1000:E)<=(H:E):=by exact_mod_cast q6
   linarith
 have w8:∀ t∈rg K_P,((D4 N H (P_of t) L₀).card:E)<=(N:E)/((K_P:E)*(H:E)^r):=by
  intro t _;set P:=P_of t;have v0:4*(H/4)=H:=Nat.mul_div_cancel' h4H;have w7:H/4<=P:=Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) t);have q9:H<=4*P:=by omega
  have u5:4<=P:=by omega
  have w0:(0:E) < (P:E):=by exact_mod_cast (show 0 < P by omega)
  have w3:4*H<=P^2:=by
   have h1:(H/4)^2<=P^2:=Nat.pow_le_pow_left w7 2;have h2:4*H<=(H/4)^2:=by nlinarith
   omega
  have u6:0 < (H:E)^(10/9-60*ε):=by positivity
  by_cases hwin:(P:E)<=(H:E)^(10/9-60*ε)/\(N:E)<=(H:E)^(49/9-240*ε)
  ·
   have j0:D4 N H P L₀=∅:=by
    rw [Finset.eq_empty_iff_forall_notMem];intro v hv;rcases mf.mp hv with ⟨hv_ico,hcard_ge⟩;have k3:N/2<=v:=(mfo.mp hv_ico).1;have z6:v < N:=(mfo.mp hv_ico).2
    have u1:1<=v:=by
     have hN2:2<=N:=by omega
     omega
    have w4:(v:E)<=(N:E):=by exact_mod_cast z6.le
    have w2:=G3 v H P (by omega);have hRA:=S3 u1 (by omega) (by omega) w3;have hL₀_le_dyad:(L₀:E)<=((T3 v H P).card:E):=by exact_mod_cast hcard_ge.trans w2
    have ht1:(v:E)^(1/10:E)*(P:E)^(2/5:E)<=(H:E)^(99/100:E):=by
     have h1:(v:E)^(1/10:E)<=(H:E)^((49/9-240*ε)*(1/10:E)):=by
      calc
       (v:E)^(1/10:E)<=(N:E)^(1/10:E) :=rpl (ncn v) w4 (by norm_num)
       _ <= ((H:E)^(49/9-240*ε))^(1/10:E) :=rpl q2.le hwin.2 (by norm_num)
       _ = (H:E)^((49/9-240*ε)*(1/10:E)):=(rpm q0.le _ _).symm
     have h2:(P:E)^(2/5:E)<=(H:E)^((10/9-60*ε)*(2/5:E)):=by
      calc
       (P:E)^(2/5:E)<=((H:E)^(10/9-60*ε))^(2/5:E) :=rpl w0.le hwin.1 (by norm_num)
       _ = (H:E)^((10/9-60*ε)*(2/5:E)):=(rpm q0.le _ _).symm
     calc
      _ <= (H:E)^((49/9-240*ε)*(1/10:E)) * (H:E)^((10/9-60*ε)*(2/5:E)) :=mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (H:E)^((49/9-240*ε)*(1/10:E)+(10/9-60*ε)*(2/5:E)) :=(rpa q0 _ _).symm
      _ <= (H:E)^(99/100:E) :=rpe q1 (by linarith)
    have ht2:(P:E)^(2/3:E)*(H:E)^(1/6:E)<=(H:E)^(99/100:E):=by
     have h1:(P:E)^(2/3:E)<=(H:E)^((10/9-60*ε)*(2/3:E)):=by
      calc
       (P:E)^(2/3:E)<=((H:E)^(10/9-60*ε))^(2/3:E) :=rpl w0.le hwin.1 (by norm_num)
       _ = (H:E)^((10/9-60*ε)*(2/3:E)):=(rpm q0.le _ _).symm
     calc
      _ <= (H:E)^((10/9-60*ε)*(2/3:E))*(H:E)^(1/6:E) :=mlr h1 (by positivity)
      _ = (H:E)^((10/9-60*ε)*(2/3:E)+1/6):=(rpa q0 _ _).symm
      _ <= (H:E)^(99/100:E):=rpe q1 (by linarith)
    have ht3:(H:E)^(1/4:E)*(P:E)/(v:E)^(1/4:E)<=2*(H:E)^(99/100:E):=by
     have e3:(H:E)^4/16<=(v:E):=by
      have h1:N<=2*v+1:=by omega
      have h1R:(N:E)<=2*(v:E)+1:=by exact_mod_cast h1
      have u0:(1000:E)<=(H:E):=by exact_mod_cast q6
      have e1:(16:E)<=(H:E)^4:=by
       have hsq:(100:E)<=(H:E)^2:=by nlinarith
       nlinarith
      linarith
     have e4:(H:E)/2<=(v:E)^(1/4:E):=by
      have h1:((H:E)/2)^4<=(v:E):=by
       have:((H:E)/2)^4=(H:E)^4/16:=by ring
       linarith
      have hrp:=rpl (by positivity) h1 (by norm_num:(0:E)<=1/4);rw [← rpn ((H:E)/2) 4,← rpm (by positivity)] at hrp;norm_num at hrp;exact hrp
     calc
      (H:E)^(1/4:E)*(P:E)/(v:E)^(1/4:E)
        <= (H:E)^(1/4:E)*(H:E)^(10/9-60*ε)/((H:E)/2) :=
       div_le_div₀ (by positivity)
        (mll hwin.1 (by positivity))
        (by positivity) e4
      _ = 2*((H:E)^(1/4+(10/9-60*ε))*(H:E)^(-(1:E))):=by
       rw [rpa q0,rpow_neg q0.le,rpow_one];field_simp [q0.ne']
      _ = 2*(H:E)^(1/4+(10/9-60*ε)-1):=by rw [← rpa q0,← sub_eq_add_neg]
      _ <= 2*(H:E)^(99/100:E) :=mll (rpe q1 (by linarith)) (by norm_num)
    have ht4:(1:E)<=(H:E)^(99/100:E):=one_le_rpow q1 (by norm_num);have o5:((T3 v H P).card:E)<=15*10^5*(H:E)^(99/100:E):=by linarith
    have hL₀_gt:15*10^5*(H:E)^(99/100:E) < (L₀:E):=by
     have h1:32*(K_P:E)*(15*10^5) < (H:E)^(1/100:E):=by
      have h2:32*(K_P:E)*(15*10^5)<=288*10^6*LogH:=by linarith
      have h3:288*10^6*LogH < 10^10*LogH^2:=by nlinarith
      linarith
     have h2:(15*10^5)*(H:E)^(99/100:E) < (H:E)/(32*(K_P:E)):=by
      rw [lt_div_iff₀ (by positivity)]
      calc
       (15*10^5)*(H:E)^(99/100:E)*(32*(K_P:E))
         = (32*(K_P:E)*(15*10^5))*(H:E)^(99/100:E):=by ring
       _ < (H:E)^(1/100:E)*(H:E)^(99/100:E) :=mul_lt_mul_of_pos_right h1 (by positivity)
       _ = (H:E):=by rw [← rpa q0];norm_num
     linarith
    linarith
   rw [j0,Finset.card_empty,Nat.cast_zero];positivity
  ·
   let D:ℕ:=⌈8*((H:E)/(L₀:E))^(3/2:E)⌉₊+2;let D':ℕ:=⌈32*((H:E)/(L₀:E))^2⌉₊+2
   have hHL₀_le:(H:E)/(L₀:E)<=192*LogH:=by
    have hL₀_pos:(0:E) < (L₀:E):=by exact_mod_cast (show 0 < L₀ by omega)
    calc
     (H:E)/(L₀:E)<=(H:E)/((H:E)/(32*(K_P:E))) :=dll q0.le (by positivity) hL₀_lb
     _ = 32*(K_P:E):=by field_simp [q0.ne',q8.ne']
     _ <= 192*LogH:=by linarith
   have z0:8*(H:E)^3/(D:E)^2<=(L₀:E)^3/8:=by
    have h1:8*((H:E)/(L₀:E))^(3/2:E)<=(D:E):=by
     have:=Nat.le_ceil (8*((H:E)/(L₀:E))^(3/2:E))
     have h2:((⌈8*((H:E)/(L₀:E))^(3/2:E)⌉₊:ℕ):E)<=(D:E):=by dsimp [D];push_cast;linarith
     exact this.trans h2
    have hsq:64*((H:E)/(L₀:E))^3<=(D:E)^2:=by
     have hp:=pow_le_pow_left₀ (by positivity) h1 2;rw [mul_pow,← rpn (((H:E)/(L₀:E))^(3/2:E)) 2,← rpm (by positivity)] at hp;have h32:(3/2:E)*((2:ℕ):E)=(3:ℕ):=by norm_num
     rw [h32,rpn] at hp;linarith
    have hL₀_pos:(0:E) < (L₀:E):=by exact_mod_cast (show 0 < L₀ by omega)
    have u9:(0:E) < (D:E):=by dsimp [D];positivity
    rw [div_le_div_iff₀ (pow_pos u9 2) (by norm_num)];have o1:=mll hsq (pow_nonneg hL₀_pos.le 3);have u2:(L₀:E)^3*(64*((H:E)/(L₀:E))^3)=64*(H:E)^3:=by field_simp [hL₀_pos.ne']
    linarith
   have v9:4*(L₀:E)*(H:E)^2/(D':E)<=(L₀:E)^3/8:=by
    have h1:32*((H:E)/(L₀:E))^2<=(D':E):=by
     have:=Nat.le_ceil (32*((H:E)/(L₀:E))^2)
     have h2:((⌈32*((H:E)/(L₀:E))^2⌉₊:ℕ):E)<=(D':E):=by dsimp [D'];push_cast;linarith
     exact this.trans h2
    have hL₀_pos:(0:E) < (L₀:E):=by exact_mod_cast (show 0 < L₀ by omega)
    have v8:(0:E) < (D':E):=by dsimp [D'];positivity
    rw [div_le_div_iff₀ v8 (by norm_num)];have o1:=mll h1 (pow_nonneg hL₀_pos.le 3);have u2:(L₀:E)^3*(32*((H:E)/(L₀:E))^2)=32*(L₀:E)*(H:E)^2:=by field_simp [hL₀_pos.ne']
    linarith
   have v7:D<=H:=by
    have h1:(D:E)<=8*(192*LogH)^(3/2:E)+3:=by
     have hlt:=Nat.ceil_lt_add_one (by positivity:(0:E)<=8*((H:E)/(L₀:E))^(3/2:E));have hrp:((H:E)/(L₀:E))^(3/2:E)<=(192*LogH)^(3/2:E) :=rpl (by positivity) hHL₀_le (by norm_num)
     have k2:(D:E)=(⌈8*((H:E)/(L₀:E))^(3/2:E)⌉₊:E)+2:=by dsimp [D];push_cast;ring
     linarith
    have h2:(192*LogH)^(3/2:E)<=(192*LogH)^2:=by
     have o3:(1:E)<=192*LogH:=by linarith
     calc
      _ <= (192*LogH)^(2:E):=rpe o3 (by norm_num)
      _ = (192*LogH)^2:=rpn _ 2
    have h3:(D:E)<=10^10*LogH^2:=by nlinarith
    have h4:(H:E)^(1/100:E)<=(H:E):=by
     calc
      _ <= (H:E)^(1:E):=rpe q1 (by norm_num)
      _ = (H:E):=rpow_one _
    exact_mod_cast (h3.trans (j3.trans h4))
   have v1:(D':E)^(1/3:E)<=200*LogH:=by
    have h1:(D':E)<=32*(192*LogH)^2+3:=by
     have hlt:=Nat.ceil_lt_add_one (by positivity:(0:E)<=32*((H:E)/(L₀:E))^2);have hsq:=pow_le_pow_left₀ (by positivity) hHL₀_le 2;have k4:(D':E)=(⌈32*((H:E)/(L₀:E))^2⌉₊:E)+2:=by dsimp [D'];push_cast;ring
     linarith
    have h2:(D':E)<=(200*LogH)^3:=by nlinarith [sq_nonneg LogH]
    have hrp:=rpl (ncn D') h2 (by norm_num:(0:E)<=1/3);rw [← rpn (200*LogH) 3,← rpm (by positivity)] at hrp;norm_num at hrp;exact hrp
   have hdc:=R9 (P:=P) (show 1<=N by omega) (show 1<=H by omega)
    hHN (by omega) hL₀_ge10 (show 2<=D by dsimp [D];omega) (show 2<=D' by dsimp [D'];omega) z0 v9
   have e5:=C1 (show 1<=N by omega) (show 1<=H by omega) u5 q9
    (show 1<=D by dsimp [D];omega) v7 (show 1<=D' by dsimp [D'];omega)
   have o0:4*(H:E)/(L₀:E)^3*((K_P:E)*(H:E)^r) <= 2*10^8*LogH^4*(H:E)^(r-2):=by
    have h1:4*(H:E)/(L₀:E)^3<=4*(192*LogH)^3/(H:E)^2:=by
     have hL₀_pos:(0:E) < (L₀:E):=by exact_mod_cast (show 0 < L₀ by omega)
     have j1:=pow_le_pow_left₀ (by positivity) hHL₀_le 3;have u2:4*(H:E)/(L₀:E)^3=4*((H:E)/(L₀:E))^3/(H:E)^2:=by field_simp [q0.ne',hL₀_pos.ne']
     rw [u2];exact dlr (mll j1 (by norm_num)) (by positivity)
    have h2:(4*(192*LogH)^3/(H:E)^2)*((6*LogH)*(H:E)^r) = (4*192^3*6:E)*LogH^4*(H:E)^(r-2):=by
     have hHr:(H:E)^r/(H:E)^2=(H:E)^(r-2):=by
      rw [sub_eq_add_neg,rpa q0,rpow_neg q0.le,← div_eq_mul_inv,Real.rpow_two]
     calc
      (4*(192*LogH)^3/(H:E)^2)*((6*LogH)*(H:E)^r)
        = (4*192^3*6:E)*LogH^4*((H:E)^r/(H:E)^2):=by ring
      _ = (4*192^3*6:E)*LogH^4*(H:E)^(r-2):=by rw [hHr]
    calc
     4*(H:E)/(L₀:E)^3*((K_P:E)*(H:E)^r)
       <= (4*(192*LogH)^3/(H:E)^2)*((6*LogH)*(H:E)^r) :=
      mul_le_mul h1 (mlr v6 (by positivity)) (by positivity) (by positivity)
     _ = (4*192^3*6:E)*LogH^4*(H:E)^(r-2):=h2
     _ <= (2*10^8:E)*LogH^4*(H:E)^(r-2):=by
      have hnn:0<=LogH^4*(H:E)^(r-2):=by positivity
      have k6:(4*192^3*6:E)<=2*10^8:=by norm_num
      nlinarith
   let W:E:=14*10^8*LogH^4*(H:E)^(r-2);have q3:0 < W:=by dsimp [W];positivity
   have hH_10ε_le_13:(H:E)^(10*ε)<=(H:E)^(1/3:E) :=rpe q1 (by linarith);have hH_10ε_le_110:(H:E)^(10*ε)<=(H:E)^(1/10:E) :=rpe q1 (by linarith);have hLog5_10ε:10^17*LogH^5<=(H:E)^(10*ε):=j4
   have hLog4_10ε:10^17*LogH^4<=(H:E)^(10*ε):=by
    have:LogH^4<=LogH^5:=by nlinarith [pow_nonneg (show 0<=LogH by linarith) 4]
    linarith
   have hT1:W*(6000*(N:E)*(H:E)^2/(P:E)^3)<=(N:E):=by
    have hP3:(H:E)^3/64<=(P:E)^3:=by
     have h1:(H:E)/4<=(P:E):=by
      have:(H:E)<=4*(P:E):=by exact_mod_cast q9
      linarith
     have hp:=pow_le_pow_left₀ (by positivity) h1 3
     have:((H:E)/4)^3=(H:E)^3/64:=by ring
     linarith
    have o4:6000*(N:E)*(H:E)^2/(P:E)^3<=384000*(N:E)/(H:E):=by
     calc
      6000*(N:E)*(H:E)^2/(P:E)^3
        <= 6000*(N:E)*(H:E)^2/((H:E)^3/64) :=
       dll (by positivity) (by positivity) hP3
      _ = 384000*(N:E)/(H:E):=by field_simp [q0.ne'];ring
    have k0:(H:E)^(r-2)/(H:E)<=(H:E)^(-(1/3:E)):=by
     rw [div_eq_mul_inv,← Real.rpow_neg_one,← rpa q0];exact rpe q1 (by linarith)
    calc
     W*(6000*(N:E)*(H:E)^2/(P:E)^3)
       <= W*(384000*(N:E)/(H:E)):=mll o4 q3.le
     _ = (14*10^8*384000*LogH^4)*((H:E)^(r-2)/(H:E))*(N:E):=by dsimp [W];ring
     _ <= (10^17*LogH^4)*(H:E)^(-(1/3:E))*(N:E):=by
      have hc:(14*10^8*384000:E)*LogH^4<=10^17*LogH^4 :=mlr (by norm_num) (by positivity);exact mlr (mul_le_mul hc k0 (by positivity) (by positivity)) q2.le
     _ <= (H:E)^(1/3:E)*(H:E)^(-(1/3:E))*(N:E) :=mlr (mlr (hLog4_10ε.trans hH_10ε_le_13) (by positivity)) q2.le
     _ = (N:E):=by rw [← rpa q0];norm_num
   have hT2:W*(200*(N:E)*(H:E)/(P:E)^3)<=(N:E):=by
    have hle:200*(N:E)*(H:E)/(P:E)^3<=6000*(N:E)*(H:E)^2/(P:E)^3:=by
     apply dlr _ (by positivity);have k9:(H:E)<=(H:E)^2:=by nlinarith
     have h1:200*(H:E)<=6000*(H:E)^2:=by linarith
     have h2:=mll h1 q2.le;linarith
    exact (mll hle q3.le).trans hT1
   have hT3:W*(200000*(H:E)^3)<=(N:E):=by
    have k1:(H:E)^(r-2)*(H:E)^3<=(H:E)^(11/3:E):=by
     rw [← rpn (H:E) 3,← rpa q0];exact rpe q1 (by push_cast;linarith)
    calc
     W*(200000*(H:E)^3)
       = (14*10^8*200000*LogH^4)*((H:E)^(r-2)*(H:E)^3):=by
      dsimp [W];ring
     _ <= (10^17*LogH^4)*(H:E)^(11/3:E):=by
      have hc:(14*10^8*200000:E)*LogH^4<=10^17*LogH^4 :=mlr (by norm_num) (by positivity);exact mul_le_mul hc k1 (by positivity) (by positivity)
     _ <= (H:E)^(1/3:E)*(H:E)^(11/3:E) :=mlr (hLog4_10ε.trans hH_10ε_le_13) (by positivity)
     _ = (H:E)^4:=by rw [← rpa q0];norm_num
     _ <= (N:E):=q7
   have hT4:W*min (10^7*(N:E)*(H:E)/(P:E)^(3/2:E))
     (4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E))<=(N:E):=by
    by_cases hPgt:(H:E)^(10/9-60*ε) < (P:E)
    ·
     have j5:(H:E)^(5/3-90*ε)<=(P:E)^(3/2:E):=by
      have hrp:=rpl (by positivity) hPgt.le (by norm_num:(0:E)<=3/2);rw [← rpm q0.le] at hrp;convert hrp using 2;ring
     have o7:(H:E)^(r-2)*(H:E)/(H:E)^(5/3-90*ε) = (H:E)^(-(10*ε)):=by
      rw [div_eq_mul_inv,← rpow_neg q0.le]
      conv_lhs=>arg 1;arg 2;rw [← rpow_one (H:E)]
      rw [← rpa q0,← rpa q0];congr 1;dsimp [ε];ring
     calc
      W*min _ _ <= W*(10^7*(N:E)*(H:E)/(P:E)^(3/2:E)) :=mll (min_le_left _ _) q3.le
      _ <= W*(10^7*(N:E)*(H:E)/(H:E)^(5/3-90*ε)) :=mll (dll (by positivity) (by positivity) j5) q3.le
      _ = (14*10^15*LogH^4)*((H:E)^(r-2)*(H:E)/(H:E)^(5/3-90*ε))*(N:E):=by dsimp [W];ring
      _ = (14*10^15*LogH^4)*(H:E)^(-(10*ε))*(N:E):=by rw [o7]
      _ <= (10^17*LogH^4)*(H:E)^(-(10*ε))*(N:E):=by
       have hc:(14*10^15:E)*LogH^4<=10^17*LogH^4 :=mlr (by norm_num) (by positivity);exact mlr (mlr hc (by positivity)) q2.le
      _ <= (H:E)^(10*ε)*(H:E)^(-(10*ε))*(N:E) :=mlr (mlr hLog4_10ε (by positivity)) q2.le
      _ = (N:E):=by rw [← rpa q0];simp
    ·
     push Not at hPgt
     have j7:(H:E)^(49/9-240*ε) < (N:E):=by
      by_contra hle;push Not at hle;exact hwin ⟨hPgt,hle⟩
     have j6:(P:E)^(1/2:E)<=(H:E)^(5/9-30*ε):=by
      have hrp:=rpl w0.le hPgt (by norm_num:(0:E)<=1/2);rw [← rpm q0.le] at hrp;convert hrp using 2;ring
     have u8:(H:E)^(49/18-120*ε)<=(N:E)^(1/2:E):=by
      have hrp:=rpl (by positivity) j7.le (by norm_num:(0:E)<=1/2);rw [← rpm q0.le] at hrp;convert hrp using 2;ring
     have q4:(H:E)^(r-2)*(H:E)^(3/2:E)*(H:E)^(5/9-30*ε) = (H:E)^(49/18-130*ε):=by
      rw [← rpa q0,← rpa q0];congr 1;dsimp [ε];ring
     calc
      W*min _ _ <= W*(4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E)) :=mll (min_le_right _ _) q3.le
      _ <= W*(4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(H:E)^(5/9-30*ε)):=by
       apply mll _ q3.le;exact mll j6 (by positivity)
      _ = (14*4*10^12*LogH^4) * ((H:E)^(r-2)*(H:E)^(3/2:E)*(H:E)^(5/9-30*ε)) * (N:E)^(1/2:E):=by dsimp [W];ring
      _ = (56*10^12*LogH^4)*(H:E)^(49/18-130*ε)*(N:E)^(1/2:E):=by rw [q4];ring
      _ <= (10^17*LogH^4)*(H:E)^(49/18-130*ε)*(N:E)^(1/2:E):=by
       have hc:(56*10^12:E)*LogH^4<=10^17*LogH^4 :=mlr (by norm_num) (by positivity);exact mlr (mlr hc (by positivity)) (by positivity)
      _ <= (H:E)^(10*ε)*(H:E)^(49/18-130*ε)*(N:E)^(1/2:E) :=mlr (mlr hLog4_10ε (by positivity)) (by positivity)
      _ = (H:E)^(49/18-120*ε)*(N:E)^(1/2:E):=by rw [← rpa q0];congr 2;ring
      _ <= (N:E)^(1/2:E)*(N:E)^(1/2:E) :=mlr u8 (by positivity)
      _ = (N:E):=by rw [← rpa q2];norm_num
   have hT5:W*(300*(N:E)^(3/5:E)*(H:E)^(6/5:E))<=(N:E):=by
    have j8:(H:E)^(2-10*ε)<=(N:E)^(2/5:E):=by
     have hrp:=rpl (by positivity) w1 (by norm_num:(0:E)<=2/5);rw [← rpm q0.le] at hrp;convert hrp using 2;ring
    have q4:(H:E)^(1/10:E)*((H:E)^(r-2)*(H:E)^(6/5:E)) <= (H:E)^(2-10*ε):=by
     rw [← rpa q0,← rpa q0];exact rpe q1 (by dsimp [ε];linarith)
    calc
     W*(300*(N:E)^(3/5:E)*(H:E)^(6/5:E))
       = (42*10^10*LogH^4)*((H:E)^(r-2)*(H:E)^(6/5:E)) * (N:E)^(3/5:E):=by dsimp [W];ring
     _ <= (10^17*LogH^4)*((H:E)^(r-2)*(H:E)^(6/5:E)) * (N:E)^(3/5:E):=by
      have hc:(42*10^10:E)*LogH^4<=10^17*LogH^4 :=mlr (by norm_num) (by positivity);exact mlr (mlr hc (by positivity)) (by positivity)
     _ <= (H:E)^(1/10:E)*((H:E)^(r-2)*(H:E)^(6/5:E)) * (N:E)^(3/5:E) := mlr
       (mlr (hLog4_10ε.trans hH_10ε_le_110) (by positivity)) (by positivity)
     _ <= (H:E)^(2-10*ε)*(N:E)^(3/5:E) :=mlr q4 (by positivity)
     _ <= (N:E)^(2/5:E)*(N:E)^(3/5:E) :=mlr j8 (by positivity)
     _ = (N:E):=by rw [← rpa q2];norm_num
   have hT6:W*(800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E))<=(N:E):=by
    have j9:(H:E)^(5/3-25*ε/3)<=(N:E)^(1/3:E):=by
     have hrp:=rpl (by positivity) w1 (by norm_num:(0:E)<=1/3);rw [← rpm q0.le] at hrp;convert hrp using 2;ring
    have q4:(H:E)^(10*ε)*((H:E)^(r-2)*(H:E)) <= (H:E)^(5/3-25*ε/3):=by
     conv_lhs=>arg 2;arg 2;rw [← rpow_one (H:E)]
     rw [← rpa q0,← rpa q0];exact rpe q1 (by dsimp [ε];linarith)
    calc
     W*(800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E))
       <= W*(800*(200*LogH)*(H:E)*(N:E)^(2/3:E)):=by
      apply mll _ q3.le;have h1:800*(D':E)^(1/3:E)<=800*(200*LogH) :=mll v1 (by norm_num);exact mlr (mlr h1 q0.le) (by positivity)
     _ = (224*10^12*LogH^5)*((H:E)^(r-2)*(H:E))*(N:E)^(2/3:E):=by dsimp [W];ring
     _ <= (10^17*LogH^5)*((H:E)^(r-2)*(H:E))*(N:E)^(2/3:E):=by
      have hc:(224*10^12:E)*LogH^5<=10^17*LogH^5 :=mlr (by norm_num) (by positivity);exact mlr (mlr hc (by positivity)) (by positivity)
     _ <= (H:E)^(10*ε)*((H:E)^(r-2)*(H:E))*(N:E)^(2/3:E) :=mlr (mlr hLog5_10ε (by positivity)) (by positivity)
     _ <= (H:E)^(5/3-25*ε/3)*(N:E)^(2/3:E) :=mlr q4 (by positivity)
     _ <= (N:E)^(1/3:E)*(N:E)^(2/3:E) :=mlr j9 (by positivity)
     _ = (N:E):=by rw [← rpa q2];norm_num
   have hT7:W*(2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E))<=(N:E):=by
    have u8:(H:E)^(5/2-25*ε/2)<=(N:E)^(1/2:E):=by
     have hrp:=rpl (by positivity) w1 (by norm_num:(0:E)<=1/2);rw [← rpm q0.le] at hrp;convert hrp using 2;ring
    have q4:(H:E)^(1/3:E)*((H:E)^(r-2)*(H:E)^(3/2:E)) <= (H:E)^(5/2-25*ε/2):=by
     rw [← rpa q0,← rpa q0];exact rpe q1 (by dsimp [ε];linarith)
    calc
     W*(2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E))
       <= W*(2000*(200*LogH)*(H:E)^(3/2:E)*(N:E)^(1/2:E)):=by
      apply mll _ q3.le;have h1:2000*(D':E)^(1/3:E)<=2000*(200*LogH) :=mll v1 (by norm_num);exact mlr (mlr h1 (by positivity)) (by positivity)
     _ = (56*10^13*LogH^5)*((H:E)^(r-2)*(H:E)^(3/2:E)) * (N:E)^(1/2:E):=by dsimp [W];ring
     _ <= (10^17*LogH^5)*((H:E)^(r-2)*(H:E)^(3/2:E)) * (N:E)^(1/2:E):=by
      have hc:(56*10^13:E)*LogH^5<=10^17*LogH^5 :=mlr (by norm_num) (by positivity);exact mlr (mlr hc (by positivity)) (by positivity)
     _ <= (H:E)^(1/3:E)*((H:E)^(r-2)*(H:E)^(3/2:E)) * (N:E)^(1/2:E) := mlr
       (mlr (hLog5_10ε.trans hH_10ε_le_13) (by positivity)) (by positivity)
     _ <= (H:E)^(5/2-25*ε/2)*(N:E)^(1/2:E) :=mlr q4 (by positivity)
     _ <= (N:E)^(1/2:E)*(N:E)^(1/2:E) :=mlr u8 (by positivity)
     _ = (N:E):=by rw [← rpa q2];norm_num
   have u4:W*(D0 N H P D D':E)<=7*(N:E):=by
    have h1:=mll e5 q3.le;rw [mul_add,mul_add,mul_add,mul_add,mul_add,mul_add] at h1;linarith
   have w5:((D4 N H P L₀).card:E)*((K_P:E)*(H:E)^r)<=(N:E):=by
    calc
     ((D4 N H P L₀).card:E)*((K_P:E)*(H:E)^r)
       <= (4*(H:E)/(L₀:E)^3*(D0 N H P D D':E)) * ((K_P:E)*(H:E)^r) :=
      mlr hdc (by positivity)
     _ = (4*(H:E)/(L₀:E)^3*((K_P:E)*(H:E)^r)) * (D0 N H P D D':E):=by ring
     _ <= (2*10^8*LogH^4*(H:E)^(r-2))*(D0 N H P D D':E) :=mlr o0 (ncn _)
     _ = (W*(D0 N H P D D':E))/7:=by dsimp [W];ring
     _ <= (7*(N:E))/7:=dlr u4 (by norm_num)
     _ = (N:E):=by ring
   exact (le_div_iff₀ (by positivity)).mpr w5
 have k5:((L3 N H).card:E) <= ((D3 N H P₁).card:E) + ∑ t∈rg K_P,((D4 N H (P_of t) L₀).card:E):=by
  have h1:(L3 N H).card<=(D3 N H P₁).card + ((rg K_P).biUnion (fun t=>D4 N H (P_of t) L₀)).card :=(clc j2).trans (Finset.card_union_le _ _)
  have h2:((rg K_P).biUnion (fun t=>D4 N H (P_of t) L₀)).card <= ∑ t∈rg K_P,(D4 N H (P_of t) L₀).card:=card_biUnion_le;exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
 have z2:∑ t∈rg K_P,((D4 N H (P_of t) L₀).card:E) <= (N:E)/(H:E)^r:=by
  calc
   _ <= ∑ _t∈rg K_P,((N:E)/((K_P:E)*(H:E)^r)):=sls w8
   _ = (K_P:E)*((N:E)/((K_P:E)*(H:E)^r)):=by simp
   _ = (N:E)/(H:E)^r:=by field_simp [q8.ne']
 have h5:4*(N:E)/(H:E)^r+(N:E)/(H:E)^r=5*(N:E)/(H:E)^r:=by ring
 linarith
theorem erdos_145_H2 :
  ∀ r : ℝ, 0 < r -> r < 8 / 3 -> ∃ C : ℝ, 0 < C /\ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    ((2 : ℝ) ^ r) ^ k * (((Finset.range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Finset.Ioo 0 (2 ^ k / 2 : ℕ), ¬ Squarefree (v + j)).card : ℝ) <= C * x := by
 intro r hr_pos hr_lt;let r':E:=max r (13/5);have w6:5/2<=r':=ltr (by norm_num) (lmr r (13/5));have w7:r' < 8/3:=max_lt hr_lt (by norm_num);have hr_le_r':r<=r':=lml _ _;let ε:E:=(8/3-r')/100
 have hε_pos:0 < ε:=by dsimp [ε];linarith
 have hε_le:ε<=1/1000:=by
  have:(13/5:E)<=r':=lmr _ _
  dsimp [ε];linarith
 obtain ⟨N_gap,hN_gap_ge,hGap⟩:=R5 hε_pos hε_le;obtain ⟨H₀,hH₀_ge,hDyad⟩:=C0 w6 w7;let K₀:ℕ:=Nat.log 2 (2*H₀)+4;let C:E:=max (10*((2:E)^r')^K₀) (100*(2:E)^r')
 have w2:0 < C:=ltl (by positivity) (lmr _ _);refine ⟨C,w2,?_⟩;rw [Filter.eventually_atTop];let X₀:E:=max (N_gap:E) ((N_gap:E)^3+100);refine ⟨X₀,?_⟩;intro x hx k;have v4:(N_gap:E)<=x:=ltr (lml _ _) hx
 have w4:(N_gap:E)^3+100<=x:=ltr (lmr _ _) hx;have v5:(100:E)<=x:=by linarith [show (0:E)<=(N_gap:E)^3 by positivity]
 let X:ℕ:=2*⌊x⌋₊+5
 have q8:N_gap<=X:=by
  have hfl:x-1 < (⌊x⌋₊:E):=Nat.sub_one_lt_floor x;have h1:(N_gap:E)<=(X:E):=by dsimp [X];push_cast;linarith
  exact_mod_cast h1
 have q4:(X:E)<=3*x:=by
  have hfl:(⌊x⌋₊:E)<=x:=Nat.floor_le (by linarith);dsimp [X];push_cast;linarith
 have v3:((2:E)^r)^k<=((2:E)^r')^k:=by
  apply pow_le_pow_left₀ (by positivity);exact rpe (by norm_num) hr_le_r'
 let badX:=(rg X).filter (fun v=>∀ j∈Finset.Ioo 0 (2^k/2),¬ Squarefree (v+j));have q0:∀ v,v∈badX<->v < X/\∀ j∈Finset.Ioo 0 (2^k/2),¬ Squarefree (v+j) := fun v=>by simp only [badX,mf,mrg]
 suffices hmain:((2:E)^r')^k*(badX.card:E)<=C*x by
  have v7:=(mlr v3 (ncn badX.card)).trans hmain
  refine (le_of_eq ?_).trans v7;congr 3;ext v;simp only [badX,X,mf]
 by_cases hk:k < K₀
 ·
  have hcard:(badX.card:E)<=3*x:=by
   have h1:badX.card<=X := (clc (fun v hv=>mrg.mpr ((q0 v).mp hv).1)).trans
     (card_range X).le
   exact (by exact_mod_cast h1:(badX.card:E)<=(X:E)).trans q4
  have u3:((2:E)^r')^k<=((2:E)^r')^K₀:=by
   have u1:(1:E)<=(2:E)^r':=one_le_rpow (by norm_num) (by linarith);exact pow_le_pow_right₀ u1 hk.le
  calc
   ((2:E)^r')^k*(badX.card:E)
     <= ((2:E)^r')^K₀*(3*x):=mul_le_mul u3 hcard (ncn _) (by positivity)
   _ = (3*((2:E)^r')^K₀)*x:=by ring
   _ <= C*x:=by
    apply mlr _ (by linarith)
    have:=lml (10*((2:E)^r')^K₀) (100*(2:E)^r')
    linarith [show (0:E)<=((2:E)^r')^K₀ by positivity]
 ·
  push Not at hk
  let H:ℕ:=2^k/2;have u5:4<=k:=by dsimp [K₀] at hk;omega
  have w1:H=2^(k-1):=by
   dsimp [H];have hk1:k=(k-1)+1:=by omega
   conv_lhs=>rw [hk1,pow_succ,Nat.mul_div_cancel _ (by norm_num)]
  have h4H:4∣H:=by
   rw [w1];have hk3:k-1=(k-3)+2:=by omega
   rw [hk3,pow_add];exact ⟨2^(k-3),by ring⟩
  have hH_ge_H₀:H₀<=H:=by
   rw [w1];have hlt:2*H₀ < 2^(Nat.log 2 (2*H₀)+1):=Nat.lt_pow_succ_log_self (by norm_num) _;have u6:2^(Nat.log 2 (2*H₀)+1)<=2^(k-1) :=Nat.pow_le_pow_right (by norm_num) (by dsimp [K₀] at hk;omega);omega
  have u2:((2:E)^r')^k=(2:E)^r'*(H:E)^r':=by
   have q6:(0:E) < (H:E):=by exact_mod_cast (show 0 < H by omega)
   have h2k:(2:E)^k=2*(H:E):=by
    rw [w1];push_cast;have hk1:k=(k-1)+1:=by omega
    conv_lhs=>rw [hk1,pow_succ]
    ring
   calc
    ((2:E)^r')^k=((2:E)^k)^r':=by
     rw [← rpn ((2:E)^r') k,← rpm (by norm_num),mul_comm,rpm (by norm_num),rpn]
    _ = (2*(H:E))^r':=by rw [h2k]
    _ = (2:E)^r'*(H:E)^r':=mul_rpow (by norm_num) q6.le
  by_cases hH_big:(X:E)^(1/5+ε)<=(H:E)
  ·
   have w8:badX=∅:=by
    rw [Finset.eq_empty_iff_forall_notMem];intro v hv;rcases (q0 v).mp hv with ⟨hv_lt,hno⟩;obtain ⟨j,hj,hsq⟩:=hGap X q8 v H hv_lt hH_big;exact hno j hj hsq
   rw [w8,Finset.card_empty,Nat.cast_zero,mul_zero];exact mul_nonneg w2.le (by linarith)
  ·
   push Not at hH_big
   let M_lo:ℕ:=Nat.log 2 N_gap;let M_hi:ℕ:=Nat.log 2 X
   have w9:badX⊆rg N_gap ∪
     (Finset.Icc M_lo M_hi).biUnion (fun m=>L3 (2^(m+1)) H):=by
    intro v hv;rcases (q0 v).mp hv with ⟨hv_lt,hno⟩
    by_cases hsm:v < N_gap
    · exact Finset.mem_union_left _ (mrg.mpr hsm)
    ·
     apply Finset.mem_union_right
     push Not at hsm
     let m:=Nat.log 2 v;have w3:M_lo<=m:=Nat.log_mono_right hsm;have v8:m<=M_hi:=Nat.log_mono_right hv_lt.le;have v6:2^m<=v:=Nat.pow_log_le_self 2 (by omega);have w5:v < 2^(m+1):=Nat.lt_pow_succ_log_self (by norm_num) v
     have v9:2^(m+1)/2=2^m:=by rw [pow_succ,Nat.mul_div_cancel _ (by norm_num)]
     exact mbu.mpr ⟨m,mfc.mpr ⟨w3,v8⟩,mf.mpr ⟨mfo.mpr ⟨v9 ▸ v6,w5⟩,hno⟩⟩
   have q3:(badX.card:E) <= (N_gap:E)+∑ m∈Finset.Icc M_lo M_hi,((L3 (2^(m+1)) H).card:E):=by
    have h1:badX.card<=(rg N_gap).card + ((Finset.Icc M_lo M_hi).biUnion (fun m=>L3 (2^(m+1)) H)).card :=(clc w9).trans (Finset.card_union_le _ _)
    have h2:((Finset.Icc M_lo M_hi).biUnion (fun m=>L3 (2^(m+1)) H)).card <= ∑ m∈Finset.Icc M_lo M_hi,(L3 (2^(m+1)) H).card:=card_biUnion_le;rw [card_range] at h1;exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
   have v0:∀ m∈Finset.Icc M_lo M_hi,((L3 (2^(m+1)) H).card:E)<=5*((2^(m+1):ℕ):E)/(H:E)^r':=by
    intro m hm;have w3:M_lo<=m:=(mfc.mp hm).1
    have v2:N_gap<=2^(m+1):=by
     have h1:N_gap < 2^(M_lo+1):=Nat.lt_pow_succ_log_self (by norm_num) N_gap;have h2:2^(M_lo+1)<=2^(m+1):=Nat.pow_le_pow_right (by norm_num) (by omega);omega
    by_cases hH_ge_Nm:((2^(m+1):ℕ):E)^(1/5+ε)<=(H:E)
    ·
     have w8:L3 (2^(m+1)) H=∅:=by
      rw [Finset.eq_empty_iff_forall_notMem];intro v hv;rcases mf.mp hv with ⟨hv_ico,hno⟩;obtain ⟨j,hj,hsq⟩:=hGap (2^(m+1)) v2 v H (mfo.mp hv_ico).2 hH_ge_Nm;exact hno j hj hsq
     rw [w8,Finset.card_empty,Nat.cast_zero];positivity
    ·
     push Not at hH_ge_Nm
     exact hDyad (2^(m+1)) H hH_ge_H₀ h4H hH_ge_Nm
   have u0:∑ m∈Finset.Icc M_lo M_hi,((2^(m+1):ℕ):E)<=4*(X:E):=by
    have hsub:Finset.Icc M_lo M_hi⊆rg (M_hi+1):=by
     intro m hm;exact mrg.mpr (Nat.lt_succ_of_le (mfc.mp hm).2)
    have q5:∑ m∈rg (M_hi+1),(2:E)^(m+1) = 2*((2:E)^(M_hi+1)-1):=by
     induction M_hi with
     | zero=>norm_num
     | succ n ih =>
      rw [sum_range_succ,ih,pow_succ];ring
    have u4:(2:E)^M_hi<=(X:E):=by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    calc
     ∑ m∈Finset.Icc M_lo M_hi,((2^(m+1):ℕ):E)
       <= ∑ m∈rg (M_hi+1),((2^(m+1):ℕ):E) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>ncn _)
     _ = ∑ m∈rg (M_hi+1),(2:E)^(m+1):=by apply sum_congr rfl;intro m _;push_cast;rfl
     _ = 2*((2:E)^(M_hi+1)-1):=q5
     _ <= 4*(2:E)^M_hi:=by rw [pow_succ];linarith
     _ <= 4*(X:E):=by linarith
   have q2:(H:E)^r'*(N_gap:E)<=(X:E):=by
    have q9:(0:E) < (X:E):=by exact_mod_cast (show 0 < X by omega)
    have v1:(1:E)<=(X:E):=by exact_mod_cast (show 1<=X by omega)
    have hHr':(H:E)^r'<=(X:E)^(2/3:E):=by
     calc
      (H:E)^r'<=((X:E)^(1/5+ε))^r' :=rpl (ncn H) hH_big.le (by linarith)
      _ = (X:E)^((1/5+ε)*r'):=(rpm q9.le _ _).symm
      _ <= (X:E)^(2/3:E) :=rpe v1 (by nlinarith)
    have w0:(N_gap:E)<=(X:E)^(1/3:E):=by
     have h1:(N_gap:E)^3<=(X:E):=by
      have hfl:x-1 < (⌊x⌋₊:E):=Nat.sub_one_lt_floor x;dsimp [X];push_cast;linarith
     have hrp:=rpl (by positivity) h1 (by norm_num:(0:E)<=1/3);rw [← rpn (N_gap:E) 3,← rpm (ncn _)] at hrp;norm_num at hrp;exact hrp
    calc
     (H:E)^r'*(N_gap:E)<=(X:E)^(2/3:E)*(X:E)^(1/3:E) :=mul_le_mul hHr' w0 (ncn _) (by positivity)
     _ = (X:E):=by rw [← rpa q9];norm_num
   have q6:(0:E) < (H:E):=by exact_mod_cast (show 0 < H by omega)
   have q1:0 < (H:E)^r':=rpow_pos_of_pos q6 r'
   have q7:(H:E)^r'*∑ m∈Finset.Icc M_lo M_hi,((L3 (2^(m+1)) H).card:E) <= 20*(X:E):=by
    calc
     (H:E)^r'*∑ m∈Finset.Icc M_lo M_hi,((L3 (2^(m+1)) H).card:E)
       <= (H:E)^r'*∑ m∈Finset.Icc M_lo M_hi,(5*((2^(m+1):ℕ):E)/(H:E)^r') :=
      mll (sls v0) q1.le
     _ = 5*∑ m∈Finset.Icc M_lo M_hi,((2^(m+1):ℕ):E):=by
      rw [mul_sum,mul_sum];apply sum_congr rfl;intro m _;field_simp [q1.ne']
     _ <= 5*(4*(X:E)):=mll u0 (by norm_num)
     _ = 20*(X:E):=by ring
   calc
    ((2:E)^r')^k*(badX.card:E)
      = (2:E)^r'*((H:E)^r'*(badX.card:E)):=by rw [u2];ring
    _ <= (2:E)^r'*((H:E)^r' * ((N_gap:E)+∑ m∈Finset.Icc M_lo M_hi,((L3 (2^(m+1)) H).card:E))) :=mll (mll q3 q1.le) (by positivity)
    _ = (2:E)^r'*((H:E)^r'*(N_gap:E) + (H:E)^r'*∑ m∈Finset.Icc M_lo M_hi,((L3 (2^(m+1)) H).card:E)):=by ring
    _ <= (2:E)^r'*((X:E)+20*(X:E)) :=mll (add_le_add q2 q7) (by positivity)
    _ = 21*(2:E)^r'*(X:E):=by ring
    _ <= 21*(2:E)^r'*(3*x) :=mll q4 (by positivity)
    _ = (63*(2:E)^r')*x:=by ring
    _ <= C*x:=by
     apply mlr _ (by linarith)
     have:=lmr (10*((2:E)^r')^K₀) (100*(2:E)^r')
     linarith [show (0:E) < (2:E)^r' by positivity]
end
end Erdos145H2Proof

namespace SquarefreeGapGlue
open Filter Finset Erdos145
open scoped Topology BigOperators

private abbrev R := ℝ

private lemma sqf_dvd {m : ℕ} : ¬ Squarefree m ↔ ∃ p, Nat.Prime p ∧ p ^ 2 ∣ m := by
  constructor
  · intro h; rw [Nat.squarefree_iff_prime_squarefree] at h; push Not at h
    rcases h with ⟨p, hp, hd⟩; exact ⟨p, hp, by simpa [sq] using hd⟩
  · rintro ⟨p, hp, hd⟩ hs; exact hp.not_isUnit (hs p (by simpa [sq] using hd))

private lemma dvd_cnt (n a d : ℕ) (hd : 0 < d) :
    ((Icc 1 n).filter (fun m => d ∣ m + a)).card <= n / d + 2 := by
  have hi : Set.InjOn (fun m => (m + a) / d) (((Icc 1 n).filter (fun m => d ∣ m + a)) : Set ℕ) := by
    intro x hx y hy h; dsimp only at h
    have e1 := Nat.mul_div_cancel' (mem_filter.mp hx).2
    have e2 := Nat.mul_div_cancel' (mem_filter.mp hy).2
    rw [h] at e1; omega
  have hm : Set.MapsTo (fun m => (m + a) / d)
      (((Icc 1 n).filter (fun m => d ∣ m + a)) : Set ℕ) ((Icc (a / d) ((n + a) / d)) : Set ℕ) := by
    intro m h; have h1 := mem_Icc.mp (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩
  have hc := card_le_card_of_injOn (fun m => (m + a) / d) hm hi; rw [Nat.card_Icc] at hc
  have hdiv : (n + a) / d <= n / d + a / d + 1 := by
    have h1 := Nat.div_add_mod n d; have h2 := Nat.div_add_mod a d
    have h3 := Nat.mod_lt n hd; have h4 := Nat.mod_lt a hd
    have := Nat.div_lt_of_lt_mul (by rw [mul_comm]; nlinarith : n + a < d * (n / d + a / d + 2))
    omega
  exact hc.trans (Nat.sub_le_iff_le_add.mpr (by omega))

private lemma inv_sq_sum (B K : ℕ) (hB : 2 <= B) :
    ∑ p ∈ Icc B K, (1 : R) / (p : R) ^ 2 <= 1 / ((B - 1 : ℕ) : R) := by
  by_cases hBK : B <= K
  · have ht : ∀ p ∈ Icc B K, (1 : R) / (p : R) ^ 2 <= 1 / ((p - 1 : ℕ) : R) - 1 / (p : R) := by
      intro p hp; have hp2 : 2 <= p := hB.trans (mem_Icc.mp hp).1
      have hp0 : (0 : R) < p := by exact_mod_cast (by omega : 0 < p)
      have hpm : ((p - 1 : ℕ) : R) = (p : R) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hpm0 : (0 : R) < (p : R) - 1 := by linarith [show (2 : R) <= p by exact_mod_cast hp2]
      rw [hpm, div_sub_div _ _ hpm0.ne' hp0.ne', one_mul, mul_one, sub_sub_cancel,
        div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have htel : ∀ n : ℕ, ∑ p ∈ Icc B (B + n), ((1 : R) / ((p - 1 : ℕ) : R) - 1 / (p : R)) =
        1 / ((B - 1 : ℕ) : R) - 1 / ((B + n : ℕ) : R) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have hI : Icc B (B + (n + 1)) = insert (B + (n + 1)) (Icc B (B + n)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hI, sum_insert (by simp), ih, show B + (n + 1) - 1 = B + n by omega]; ring
    have hs := sum_le_sum ht; have hK : K = B + (K - B) := by omega
    rw [hK] at hs ⊢; rw [htel] at hs
    linarith [show (0 : R) <= 1 / ((B + (K - B) : ℕ) : R) by positivity]
  · rw [Icc_eq_empty hBK, sum_empty]; positivity

private lemma per_dens {P : ℕ -> Prop} [DecidablePred P] {M : ℕ} (hM : 0 < M)
    (hp : ∀ n, P (n + M) ↔ P n) :
    Tendsto (fun n : ℕ => (((Icc 1 n).filter P).card : R) / n) atTop
      (𝓝 ((((range M).filter P).card : R) / M)) := by
  let c := ((range M).filter P).card
  have hsh : ∀ k t, P (t + k * M) ↔ P t := by
    intro k; induction k with
    | zero => intro t; simp
    | succ k ih => intro t; rw [show t + (k + 1) * M = (t + k * M) + M by ring, hp, ih]
  have hmul : ∀ q : ℕ, ((range (q * M)).filter P).card = q * c := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      have hqm : (q + 1) * M = q * M + M := by ring
      have hsp : (range ((q + 1) * M)).filter P =
          (range (q * M)).filter P ∪ ((range M).filter P).image (fun r => q * M + r) := by
        ext x; simp only [mem_union, mem_filter, mem_range, mem_image]; constructor
        · rintro ⟨hx, hPx⟩; by_cases hlt : x < q * M
          · exact Or.inl ⟨hlt, hPx⟩
          · exact Or.inr ⟨x - q * M, ⟨by omega,
              (hsh q (x - q * M)).mp (by rwa [show x - q * M + q * M = x by omega])⟩, by omega⟩
        · rintro (⟨hx, hPx⟩ | ⟨r, ⟨hr, hPr⟩, rfl⟩)
          · exact ⟨by omega, hPx⟩
          · exact ⟨by omega, by rw [add_comm]; exact (hsh q r).mpr hPr⟩
      have hdis : Disjoint ((range (q * M)).filter P)
          (((range M).filter P).image (fun r => q * M + r)) := by
        rw [disjoint_left]; intro x hx hy; simp only [mem_filter, mem_range, mem_image] at hx hy
        rcases hy with ⟨r, _, rfl⟩; omega
      rw [hsp, card_union_of_disjoint hdis, ih,
        card_image_of_injective _ (fun a b h => by omega)]; ring
  have hbd : ∀ n : ℕ, 0 < n ->
      |(((Icc 1 n).filter P).card : R) / n - (c : R) / M| <= ((M + 1 : ℕ) : R) / n := by
    intro n hn; set q := n / M; set r := n % M
    have hqr : q * M + r = n := by rw [mul_comm]; exact Nat.div_add_mod n M
    have hr : r < M := Nat.mod_lt n hM
    have hlo : q * c <= ((range n).filter P).card := by
      rw [← hmul q]; exact card_le_card (filter_subset_filter P (range_mono (by omega)))
    have hhi : ((range n).filter P).card <= q * c + r := by
      have hs : (range n).filter P ⊆ (range (q * M)).filter P ∪ Ico (q * M) n := by
        intro x hx; simp only [mem_filter, mem_range, mem_union, mem_Ico] at hx ⊢
        by_cases h : x < q * M; exact Or.inl ⟨h, hx.2⟩; exact Or.inr ⟨by omega, hx.1⟩
      calc _ <= ((range (q * M)).filter P ∪ Ico (q * M) n).card := card_le_card hs
        _ <= ((range (q * M)).filter P).card + (Ico (q * M) n).card := card_union_le _ _
        _ = q * c + r := by rw [hmul q, Nat.card_Ico]; omega
    have hd1 : ((range n).filter P).card <= ((Icc 1 n).filter P).card + 1 := by
      have hs : (range n).filter P ⊆ (Icc 1 n).filter P ∪ {0} := by
        intro x hx; simp only [mem_filter, mem_range, mem_union, mem_Icc, mem_singleton] at hx ⊢
        by_cases h : x = 0; exact Or.inr h; exact Or.inl ⟨⟨by omega, by omega⟩, hx.2⟩
      exact (card_le_card hs).trans ((card_union_le _ _).trans (by simp))
    have hd2 : ((Icc 1 n).filter P).card <= ((range n).filter P).card + 1 := by
      have hs : (Icc 1 n).filter P ⊆ (range n).filter P ∪ {n} := by
        intro x hx; simp only [mem_filter, mem_range, mem_union, mem_Icc, mem_singleton] at hx ⊢
        by_cases h : x = n; exact Or.inr h; exact Or.inl ⟨by omega, hx.2⟩
      exact (card_le_card hs).trans ((card_union_le _ _).trans (by simp))
    have hcM : (c : R) <= M := by exact_mod_cast (card_filter_le (range M) P).trans (by simp)
    have hMr : (0 : R) < M := by exact_mod_cast hM
    have hnr : (0 : R) < n := by exact_mod_cast hn
    have hqrR : (q : R) * M + r = n := by exact_mod_cast hqr
    have hrr : (r : R) <= M := by exact_mod_cast hr.le
    have hcrM : (c : R) / M * r <= M := by have := (div_le_one hMr).mpr hcM; nlinarith
    have hloR : (q : R) * c - 1 <= ((Icc 1 n).filter P).card := by
      have : (q * c : R) <= ((range n).filter P).card := by exact_mod_cast hlo
      have : (((range n).filter P).card : R) <= ((Icc 1 n).filter P).card + 1 := by exact_mod_cast hd1
      linarith
    have hhiR : (((Icc 1 n).filter P).card : R) <= (q : R) * c + r + 1 := by
      have : (((range n).filter P).card : R) <= q * c + r := by exact_mod_cast hhi
      have : (((Icc 1 n).filter P).card : R) <= ((range n).filter P).card + 1 := by exact_mod_cast hd2
      linarith
    have hme : (c : R) / M * n = q * c + (c : R) / M * r := by rw [← hqrR]; field_simp [hMr.ne']
    have h1 : -((M + 1 : ℕ) : R) <= (((Icc 1 n).filter P).card : R) - (c : R) / M * n := by
      push_cast; linarith
    have h2 : (((Icc 1 n).filter P).card : R) - (c : R) / M * n <= ((M + 1 : ℕ) : R) := by
      have : (0 : R) <= (c : R) / M * r := by positivity
      push_cast; linarith
    rw [abs_le]; constructor
    · rw [← neg_div, le_sub_iff_add_le]
      have := (div_le_div_iff_of_pos_right hnr).mpr h1
      rw [sub_div, mul_div_cancel_right₀ _ hnr.ne'] at this; linarith
    · rw [sub_le_iff_le_add]
      have := (div_le_div_iff_of_pos_right hnr).mpr h2
      rw [sub_div, mul_div_cancel_right₀ _ hnr.ne'] at this; linarith
  have hz : Tendsto (fun n : ℕ => ((M + 1 : ℕ) : R) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hz ε hε
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hlt := hN₀ n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  rw [Real.dist_eq]; linarith [hbd n (by omega)]

private lemma tuple_dens (S : Finset ℕ) :
    ∃ d : R, Tendsto
      (fun n : ℕ => (((Icc 1 n).filter (fun m => ∀ a ∈ S, Squarefree (m + a))).card : R) / n)
      atTop (𝓝 d) := by
  classical
  let F (n : ℕ) := (Icc 1 n).filter (fun m => ∀ a ∈ S, Squarefree (m + a))
  let f (n : ℕ) : R := (F n).card / (n : R)
  let Q (B m : ℕ) : Prop := ∀ p ∈ (range B).filter Nat.Prime, ∀ a ∈ S, ¬ p ^ 2 ∣ m + a
  let g (B n : ℕ) : R := (((Icc 1 n).filter (Q B)).card : R) / n
  let A := S.sup id
  have hper : ∀ B : ℕ, ∃ dB : R, Tendsto (g B) atTop (𝓝 dB) := by
    intro B; let M := ∏ p ∈ (range B).filter Nat.Prime, p ^ 2
    have hM : 0 < M := prod_pos (fun p hp => pow_pos (mem_filter.mp hp).2.pos 2)
    refine ⟨(((range M).filter (Q B)).card : R) / M, per_dens hM ?_⟩
    intro n; simp only [Q]; apply forall₂_congr; intro p hp; apply forall₂_congr; intro a _
    rw [show n + M + a = (n + a) + M by omega, Nat.dvd_add_left (dvd_prod_of_mem (fun q => q ^ 2) hp)]
  have hdiff : ∀ B n : ℕ, 2 <= B -> 0 < n ->
      0 <= g B n - f n ∧
      g B n - f n <= (S.card : R) * (1 / ((B - 1 : ℕ) : R) + 2 * ((Nat.sqrt (n + A) + 1 : ℕ) : R) / n) := by
    intro B n hB hn
    have hsub : F n ⊆ (Icc 1 n).filter (Q B) := by
      intro m hm; rcases mem_filter.mp hm with ⟨h1, hs⟩
      exact mem_filter.mpr ⟨h1, fun p hp a ha hd => (mem_filter.mp hp).2.not_isUnit (hs a ha p (by simpa [sq] using hd))⟩
    have hnr : (0 : R) < n := by exact_mod_cast hn
    refine ⟨by dsimp [f, g]; rw [sub_nonneg]; exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) hnr.le, ?_⟩
    have hcpl : ((Icc 1 n).filter (Q B)) \ F n ⊆
        S.biUnion (fun a => (Icc B (Nat.sqrt (n + A))).biUnion (fun p => (Icc 1 n).filter (fun m => p ^ 2 ∣ m + a))) := by
      intro m hm; rcases mem_sdiff.mp hm with ⟨hQ, hns⟩; rcases mem_filter.mp hQ with ⟨h1, hq⟩
      have hnot : ¬ ∀ a ∈ S, Squarefree (m + a) := fun h => hns (mem_filter.mpr ⟨h1, h⟩)
      push Not at hnot; rcases hnot with ⟨a, ha, hna⟩
      have hma : 0 < m + a := by have := (mem_Icc.mp h1).1; omega
      rcases sqf_dvd.mp hna with ⟨p, hp, hd⟩
      have hpB : B <= p := by by_contra h; exact hq p (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩) a ha hd
      have haA : a <= A := le_sup (f := id) ha
      have hps : p <= Nat.sqrt (n + A) := Nat.le_sqrt.mpr (by
        have := Nat.le_of_dvd hma hd; have := (mem_Icc.mp h1).2; nlinarith)
      exact mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hpB, hps⟩, mem_filter.mpr ⟨h1, hd⟩⟩⟩
    have hcs : (((Icc 1 n).filter (Q B)).card : R) - ((F n).card : R) <=
        (S.card : R) * ((n : R) / ((B - 1 : ℕ) : R) + 2 * ((Nat.sqrt (n + A) + 1 : ℕ) : R)) := by
      have hnat : ((Icc 1 n).filter (Q B)).card - (F n).card <=
          ∑ a ∈ S, ∑ p ∈ Icc B (Nat.sqrt (n + A)), (n / p ^ 2 + 2) := by
        rw [← card_sdiff_of_subset hsub]
        calc _ <= (S.biUnion (fun a => (Icc B (Nat.sqrt (n + A))).biUnion
                (fun p => (Icc 1 n).filter (fun m => p ^ 2 ∣ m + a)))).card := card_le_card hcpl
          _ <= ∑ a ∈ S, ((Icc B (Nat.sqrt (n + A))).biUnion
                (fun p => (Icc 1 n).filter (fun m => p ^ 2 ∣ m + a))).card := card_biUnion_le
          _ <= ∑ a ∈ S, ∑ p ∈ Icc B (Nat.sqrt (n + A)),
                ((Icc 1 n).filter (fun m => p ^ 2 ∣ m + a)).card := sum_le_sum (fun _ _ => card_biUnion_le)
          _ <= _ := sum_le_sum (fun a _ => sum_le_sum (fun p hp =>
              dvd_cnt n a (p ^ 2) (pow_pos (by have := (mem_Icc.mp hp).1; omega) 2)))
      have hcast : (((Icc 1 n).filter (Q B)).card : R) - ((F n).card : R) <=
          ∑ a ∈ S, ∑ p ∈ Icc B (Nat.sqrt (n + A)), ((n / p ^ 2 + 2 : ℕ) : R) := by
        rw [← Nat.cast_sub (card_le_card hsub)]; exact_mod_cast hnat
      have hin : ∑ p ∈ Icc B (Nat.sqrt (n + A)), ((n / p ^ 2 + 2 : ℕ) : R) <=
          (n : R) / ((B - 1 : ℕ) : R) + 2 * ((Nat.sqrt (n + A) + 1 : ℕ) : R) := by
        have hst : ∀ p ∈ Icc B (Nat.sqrt (n + A)), ((n / p ^ 2 + 2 : ℕ) : R) <= (n : R) * (1 / (p : R) ^ 2) + 2 := by
          intro p hp; have hp1 : 0 < p := by have := (mem_Icc.mp hp).1; omega
          have hd : ((n / p ^ 2 : ℕ) : R) <= (n : R) / (p : R) ^ 2 := by
            rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self n (p ^ 2)
          push_cast; linarith [show (n : R) * (1 / (p : R) ^ 2) = (n : R) / (p : R) ^ 2 by ring]
        calc _ <= ∑ p ∈ Icc B (Nat.sqrt (n + A)), ((n : R) * (1 / (p : R) ^ 2) + 2) := sum_le_sum hst
          _ = (n : R) * (∑ p ∈ Icc B (Nat.sqrt (n + A)), (1 : R) / (p : R) ^ 2) +
              2 * ((Icc B (Nat.sqrt (n + A))).card : R) := by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
          _ <= (n : R) * (1 / ((B - 1 : ℕ) : R)) + 2 * ((Nat.sqrt (n + A) + 1 : ℕ) : R) := by
              have h1 := mul_le_mul_of_nonneg_left (inv_sq_sum B (Nat.sqrt (n + A)) hB) hnr.le
              have h2 : ((Icc B (Nat.sqrt (n + A))).card : R) <= ((Nat.sqrt (n + A) + 1 : ℕ) : R) := by
                rw [Nat.card_Icc]; exact_mod_cast (by omega : Nat.sqrt (n + A) + 1 - B <= Nat.sqrt (n + A) + 1)
              linarith
          _ = _ := by ring
      calc _ <= ∑ _a ∈ S, ((n : R) / ((B - 1 : ℕ) : R) + 2 * ((Nat.sqrt (n + A) + 1 : ℕ) : R)) :=
            hcast.trans (sum_le_sum (fun _ _ => hin))
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    dsimp [f, g]; rw [← sub_div, div_le_iff₀ hnr]
    calc _ <= (S.card : R) * ((n : R) / ((B - 1 : ℕ) : R) + 2 * ((Nat.sqrt (n + A) + 1 : ℕ) : R)) := hcs
      _ = _ := by field_simp [hnr.ne']
  apply cauchySeq_tendsto_of_complete; rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨B, hB2, hBs⟩ : ∃ B : ℕ, 2 <= B ∧ (S.card : R) * (1 / ((B - 1 : ℕ) : R)) < ε / 6 := by
    obtain ⟨K, hK⟩ := exists_nat_gt ((S.card : R) * 6 / ε)
    refine ⟨K + 2, by omega, ?_⟩
    have hKp : (0 : R) < ((K + 2 - 1 : ℕ) : R) := by exact_mod_cast (by omega : 0 < K + 2 - 1)
    rw [mul_one_div, div_lt_iff₀ hKp, show ((K + 2 - 1 : ℕ) : R) = (K : R) + 1 by exact_mod_cast (by omega : K + 2 - 1 = K + 1)]
    nlinarith [(div_lt_iff₀ hε).mp hK]
  obtain ⟨dB, hdB⟩ := hper B; obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hdB (ε / 6) (by linarith)
  have hsq : Tendsto (fun n : ℕ => (S.card : R) * (2 * ((Nat.sqrt (n + A) + 1 : ℕ) : R) / n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ((Nat.sqrt (n + A) + 1 : ℕ) : R) / n) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨M, hM⟩ := exists_nat_gt (3 / δ)
      refine ⟨max (max (M ^ 2) A) 1, fun n hn => ?_⟩
      have hn1 : 0 < n := by omega
      have hNA : A <= n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hNM : M ^ 2 <= n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hnr : (0 : R) < n := by exact_mod_cast hn1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hnr]
      have hsqN : ((Nat.sqrt (n + A) : ℕ) : R) ^ 2 <= (n : R) + A := by
        exact_mod_cast (show (Nat.sqrt (n + A)) ^ 2 <= n + A by simpa [sq] using Nat.sqrt_le (n + A))
      have hle : ((Nat.sqrt (n + A) + 1 : ℕ) : R) <= 2 * Real.sqrt n + 1 := by
        have h1 : ((Nat.sqrt (n + A) : ℕ) : R) <= Real.sqrt (2 * n) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          have : (A : R) <= n := by exact_mod_cast hNA
          linarith
        have h2 : Real.sqrt (2 * n) <= 2 * Real.sqrt n := by
          rw [Real.sqrt_mul (by norm_num)]
          have : Real.sqrt 2 <= 2 := by rw [Real.sqrt_le_iff]; norm_num
          nlinarith [Real.sqrt_nonneg n]
        push_cast; linarith
      have hMp : 3 < δ * M := by linarith [(div_lt_iff₀ hδ).mp hM]
      have hMl : (M : R) <= Real.sqrt n := by rw [Real.le_sqrt (by positivity) (by positivity)]; exact_mod_cast hNM
      have hM1 : 1 <= Real.sqrt n := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn1
      have hNs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnr.le
      nlinarith [Real.sqrt_nonneg n]
    have hm0 : Tendsto (fun n : ℕ => (S.card : R) * (2 * ((Nat.sqrt (n + A) + 1 : ℕ) : R) / n))
        atTop (𝓝 ((S.card : R) * 2 * 0)) := ((tendsto_const_nhds (x := (S.card : R) * 2)).mul h0).congr (fun _ => by ring)
    simpa only [mul_zero] using hm0
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hsq (ε / 6) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun m hm n hn => ?_⟩
  have hdm := hdiff B m hB2 (by omega); have hdn := hdiff B n hB2 (by omega)
  have hgm := hN₁ m (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm)
  have hgn := hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have hsm := hN₂ m (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm)
  have hsn := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsm hsn
  rw [Real.dist_eq] at hgm hgn ⊢; rw [abs_lt] at hgm hgn ⊢; constructor <;> linarith

private lemma next_le {n z : ℕ} (h : s n < z) (hs : Squarefree z) : s (n + 1) <= z := by
  obtain ⟨i, hi⟩ := (Nat.subset_range_nth (p := Squarefree)) (show z ∈ Set.ofPred Squarefree from hs)
  change s i = z at hi; have mono : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite
  rw [← hi] at h ⊢; exact mono.monotone (show n + 1 <= i from mono.lt_iff_lt.mp h)

private lemma next_dbl (n : ℕ) : s (n + 1) <= 2 * s n := by
  have h : Squarefree (s n) := Nat.nth_mem_of_infinite Nat.squarefree_infinite n
  obtain ⟨p, hp, hn, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (s n) h.ne_zero
  exact (next_le hn hp.squarefree).trans hu

private lemma gap_freq : ∀ k : ℕ, ∃ d : R,
    Tendsto (fun x : R => 1 / x * ((A x).filter fun n => s (n + 1) - s n = k).card) atTop (𝓝 d) := by
  classical
  intro k; by_cases hk0 : k = 0
  · subst hk0; refine ⟨0, (tendsto_const_nhds (x := (0 : R))).congr (fun x => ?_)⟩
    have he : (A x).filter (fun n => s (n + 1) - s n = 0) = ∅ := by
      rw [filter_eq_empty_iff]; intro n _
      have : s n < s (n + 1) := Nat.nth_strictMono Nat.squarefree_infinite (Nat.lt_succ_self n); omega
    rw [he]; simp
  have hkp : 0 < k := Nat.pos_of_ne_zero hk0
  let P (m : ℕ) : Prop := Squarefree m ∧ Squarefree (m + k) ∧ ∀ j ∈ Ioo 0 k, ¬ Squarefree (m + j)
  let G (T : Finset ℕ) (m : ℕ) : Prop := ∀ a ∈ insert 0 (insert k T), Squarefree (m + a)
  have hce : ∀ x : R, ((A x).filter (fun n => s (n + 1) - s n = k)).card = ((Icc 1 ⌊x⌋₊).filter P).card := by
    intro x; have hm : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite
    refine card_bij (fun n _ => s n) ?_ (fun _ _ _ _ h => hm.injective h) ?_
    · intro n hn; rcases mem_filter.mp hn with ⟨hnA, hg⟩
      have hsq : Squarefree (s n) := Nat.nth_mem_of_infinite Nat.squarefree_infinite n
      have hsu : s (n + 1) = s n + k := by have := hm (Nat.lt_succ_self n); omega
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero, (mem_Icc.mp (mem_preimage.mp hnA)).2⟩, hsq, ?_, ?_⟩
      · rw [← hsu]; exact Nat.nth_mem_of_infinite Nat.squarefree_infinite (n + 1)
      · intro j hj hsqj; have := mem_Ioo.mp hj; have := next_le (n := n) (z := s n + j) (by omega) hsqj; omega
    · intro m hm'; rcases mem_filter.mp hm' with ⟨h1, hsm, hsk, hno⟩
      obtain ⟨n, hn⟩ := (Nat.subset_range_nth (p := Squarefree)) (show m ∈ Set.ofPred Squarefree from hsm)
      change s n = m at hn
      have hnA : n ∈ A x := mem_preimage.mpr (mem_Icc.mpr ⟨Nat.zero_le _, by rw [hn]; exact (mem_Icc.mp h1).2⟩)
      have hlt : m < s (n + 1) := by rw [← hn]; exact hm (Nat.lt_succ_self n)
      have hle : s (n + 1) <= m + k := next_le (by omega) hsk
      have heq : s (n + 1) = m + k := by
        by_contra hne; have hj : s (n + 1) - m ∈ Ioo 0 k := mem_Ioo.mpr ⟨by omega, by omega⟩
        exact hno (s (n + 1) - m) hj (by rw [show m + (s (n + 1) - m) = s (n + 1) by omega]; exact Nat.nth_mem_of_infinite Nat.squarefree_infinite (n + 1))
      exact ⟨n, mem_filter.mpr ⟨hnA, by omega⟩, hn⟩
  have hIE : ∀ n : ℕ, (((Icc 1 n).filter P).card : R) / n =
      ∑ T ∈ (Ioo 0 k).powerset, (-1 : R) ^ T.card * ((((Icc 1 n).filter (G T)).card : R) / n) := by
    intro n
    have hpt : ∀ m : ℕ, (if P m then (1 : R) else 0) =
        ∑ T ∈ (Ioo 0 k).powerset, (-1 : R) ^ T.card * (if G T m then (1 : R) else 0) := by
      intro m; let ind (a : ℕ) : R := if Squarefree (m + a) then 1 else 0
      have hpr : ∏ j ∈ Ioo 0 k, (1 - ind j) = ∑ T ∈ (Ioo 0 k).powerset, (-1 : R) ^ T.card * ∏ j ∈ T, ind j := by
        have h1 : ∏ j ∈ Ioo 0 k, ((-ind j) + 1) = ∑ T ∈ (Ioo 0 k).powerset, ∏ j ∈ T, (-ind j) := by
          rw [prod_add]; exact sum_congr rfl (fun _ _ => by simp)
        rw [prod_congr rfl (fun _ _ => by ring : ∀ j ∈ Ioo 0 k, 1 - ind j = (-ind j) + 1), h1]
        exact sum_congr rfl (fun _ _ => by rw [prod_neg])
      have hL : (if P m then (1 : R) else 0) = ind 0 * ind k * ∏ j ∈ Ioo 0 k, (1 - ind j) := by
        by_cases hP : P m
        · rcases hP with ⟨h0, hk, hno⟩
          rw [if_pos ⟨h0, hk, hno⟩, show ind 0 = 1 from if_pos (by simpa using h0), show ind k = 1 from if_pos hk,
            prod_eq_one (fun j hj => by simp [ind, hno j hj])]; ring
        · rw [if_neg hP]; by_cases h0 : Squarefree m
          · by_cases hk : Squarefree (m + k)
            · have hex : ∃ j ∈ Ioo 0 k, Squarefree (m + j) := by by_contra h; push Not at h; exact hP ⟨h0, hk, h⟩
              rcases hex with ⟨j, hj, hsqj⟩; rw [prod_eq_zero hj (by simp [ind, hsqj])]; ring
            · rw [show ind k = 0 from if_neg hk]; ring
          · rw [show ind 0 = 0 from if_neg (by simpa using h0)]; ring
      have ht : ∀ T ∈ (Ioo 0 k).powerset, ind 0 * ind k * ∏ j ∈ T, ind j = if G T m then (1 : R) else 0 := by
        intro T _; by_cases hall : G T m
        · rw [if_pos hall, show ind 0 = 1 from if_pos (hall 0 (mem_insert_self _ _)),
            show ind k = 1 from if_pos (hall k (mem_insert_of_mem (mem_insert_self _ _))),
            prod_eq_one (fun j hj => if_pos (hall j (mem_insert_of_mem (mem_insert_of_mem hj))))]; ring
        · rw [if_neg hall]; dsimp [G] at hall; push Not at hall; rcases hall with ⟨a, ha, hna⟩
          rcases mem_insert.mp ha with ha0 | ha'
          · rw [ha0] at hna; rw [show ind 0 = 0 from if_neg hna]; ring
          · rcases mem_insert.mp ha' with hak | haT
            · rw [hak] at hna; rw [show ind k = 0 from if_neg hna]; ring
            · rw [prod_eq_zero haT (if_neg hna)]; ring
      rw [hL, hpr, mul_sum]; exact sum_congr rfl (fun T hT => by rw [← ht T hT]; ring)
    have hsum : (((Icc 1 n).filter P).card : R) =
        ∑ T ∈ (Ioo 0 k).powerset, (-1 : R) ^ T.card * (((Icc 1 n).filter (G T)).card : R) := by
      calc _ = ∑ m ∈ Icc 1 n, (if P m then (1 : R) else 0) := by rw [sum_boole]
        _ = ∑ m ∈ Icc 1 n, ∑ T ∈ (Ioo 0 k).powerset, (-1 : R) ^ T.card * (if G T m then (1 : R) else 0) :=
            sum_congr rfl (fun m _ => hpt m)
        _ = ∑ T ∈ (Ioo 0 k).powerset, ∑ m ∈ Icc 1 n, (-1 : R) ^ T.card * (if G T m then (1 : R) else 0) := sum_comm
        _ = _ := sum_congr rfl (fun _ _ => by rw [← mul_sum, sum_boole])
    rw [hsum, sum_div]; exact sum_congr rfl (fun _ _ => by ring)
  choose dT hdT using fun T : Finset ℕ => tuple_dens (insert 0 (insert k T))
  let d : R := ∑ T ∈ (Ioo 0 k).powerset, (-1 : R) ^ T.card * dT T
  have hnat : Tendsto (fun n : ℕ => (((Icc 1 n).filter P).card : R) / n) atTop (𝓝 d) :=
    (tendsto_finsetSum _ (fun T _ => tendsto_const_nhds.mul (hdT T))).congr (fun n => (hIE n).symm)
  refine ⟨d, ?_⟩
  have hcomp : Tendsto (fun x : R => (((Icc 1 ⌊x⌋₊).filter P).card : R) / (⌊x⌋₊ : R)) atTop (𝓝 d) :=
    hnat.comp (tendsto_atTop_atTop.mpr (fun b => ⟨(b : R), fun _ hx => Nat.le_floor hx⟩))
  have hrat : Tendsto (fun x : R => (⌊x⌋₊ : R) / x) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε; refine ⟨max (2 / ε) 1, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith [le_trans (le_max_right _ _) hx]
    have hf1 : (⌊x⌋₊ : R) <= x := Nat.floor_le hx0.le
    have hf2 : x - 1 < (⌊x⌋₊ : R) := by linarith [Nat.lt_floor_add_one x]
    have h1x : 1 / x < ε := by rw [div_lt_iff₀ hx0]; linarith [(div_le_iff₀ hε).mp (le_trans (le_max_left _ _) hx)]
    have hgt : 1 - 1 / x < (⌊x⌋₊ : R) / x := by rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hx0]; linarith
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(div_le_one hx0).mpr hf1]
  have hm := hrat.mul hcomp; rw [one_mul] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : R)] with x hx
  have hf : (0 : R) < (⌊x⌋₊ : R) := by exact_mod_cast Nat.floor_pos.mpr hx
  rw [hce x]; field_simp [hf.ne']

private lemma pack (x : R) (k : ℕ) :
    2 ^ k * ((A x).filter (fun n => Nat.log 2 (s (n + 1) - s n) = k)).card <=
    4 * ((range (2 * ⌊x⌋₊ + 5)).filter fun v => ∀ j ∈ Ioo 0 (2 ^ k / 2 : ℕ), ¬ Squarefree (v + j)).card := by
  classical
  let W := 2 ^ k; let m := (W + 1) / 2
  let G := (A x).filter fun n => Nat.log 2 (s (n + 1) - s n) = k
  let B := (range (2 * ⌊x⌋₊ + 5)).filter fun v => ∀ j ∈ Ioo 0 (W / 2), ¬ Squarefree (v + j)
  change W * G.card <= 4 * B.card
  have mono : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite
  have gap {n} (hn : n ∈ G) : W <= s (n + 1) - s n := by
    have he := (mem_filter.mp hn).2; have hp := Nat.sub_pos_of_lt (mono (Nat.lt_succ_self n))
    simpa only [he] using Nat.pow_log_le_self 2 hp.ne'
  have ep {n i} (hn : n ∈ G) (hi : i < m) : s n + i < s (n + 1) := by
    have := gap hn; have : 0 < W := pow_pos (by decide) _; dsimp [m] at hi; omega
  let f (u : ℕ × ℕ) := s u.1 + u.2
  have maps : Set.MapsTo f (G ×ˢ range m : Finset _) B := by
    rintro ⟨n, i⟩ hu; obtain ⟨hn, hi⟩ := mem_product.mp hu; change n ∈ G at hn; change i ∈ range m at hi
    have hi' := mem_range.mp hi; have := ep hn hi'
    have := (mem_Icc.mp (mem_preimage.mp (mem_filter.mp hn).1)).2; have := next_dbl n
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp [f]; omega), fun j hj sq => ?_⟩
    obtain ⟨_, _⟩ := mem_Ioo.mp hj; change Squarefree (s n + i + j) at sq
    have := next_le (n := n) (z := s n + i + j) (by omega) sq; have := gap hn; change i < (W + 1) / 2 at hi'; omega
  have inj : Set.InjOn f (G ×ˢ range m : Finset _) := by
    rintro ⟨n, i⟩ hn ⟨t, j⟩ ht he
    obtain ⟨hn, hi⟩ := mem_product.mp hn; obtain ⟨ht, hj⟩ := mem_product.mp ht
    change n ∈ G at hn; change t ∈ G at ht; change i ∈ range m at hi; change j ∈ range m at hj
    dsimp [f] at he; have := ep hn (mem_range.mp hi); have := ep ht (mem_range.mp hj)
    have nt : n = t := by
      rcases lt_trichotomy n t with h | h | h
      · have := mono.monotone (show n + 1 <= t from h); omega
      · exact h
      · have := mono.monotone (show t + 1 <= n from h); omega
    subst t; exact Prod.ext rfl (by omega)
  have hc := card_le_card_of_injOn f maps inj; simp only [card_product, card_range] at hc
  calc W * G.card <= (4 * m) * G.card := Nat.mul_le_mul_right _ (by dsimp [m]; omega)
    _ = 4 * (G.card * m) := by ring
    _ <= _ := Nat.mul_le_mul_left _ hc

private lemma trunc_sum (D : Finset ℕ) (g : ℕ -> ℕ) (a : R) (K : ℕ) :
    (∑ k ∈ range K, ((D.filter fun n => g n = k).card : R) * (k : R) ^ a) =
    ∑ n ∈ D.filter (fun n => g n < K), (g n : R) ^ a := by
  calc _ = ∑ k ∈ range K, ∑ n ∈ D.filter (fun n => g n = k), (g n : R) ^ a :=
        sum_congr rfl (fun _ _ => by rw [← nsmul_eq_mul, ← sum_const]; exact sum_congr rfl (fun _ h => by rw [(mem_filter.mp h).2]))
    _ = _ := by simpa only [mem_range] using sum_fiberwise_eq_sum_filter D (range K) g (fun n => (g n : R) ^ a)

theorem erdos_145_R1_H1_of_H2
    (est : ∀ r : R, 0 < r -> r < 8 / 3 -> ∃ C : R, 0 < C ∧ ∀ᶠ x : R in atTop, ∀ k : ℕ,
      ((2 : R) ^ r) ^ k * (((range (2 * ⌊x⌋₊ + 5)).filter fun v =>
        ∀ j ∈ Ioo 0 (2 ^ k / 2 : ℕ), ¬ Squarefree (v + j)).card : R) <= C * x) :
    OMA.R_Erdos145_erdos_145_R1.H1 := by
  classical
  have bounded : ∀ q : R, 0 < q -> q < 11 / 3 -> ∃ B : R, ∀ᶠ x : R in atTop,
      (1 / x) * (∑ n ∈ A x, ((s (n + 1) - s n : ℕ) : R) ^ q) <= B := by
    intro q hq hlim; let r := (max 0 (q - 1) + 8 / 3) / 2
    have r0 : 0 < r := by dsimp [r]; linarith [le_max_left (0 : R) (q - 1)]
    have rt : r < 8 / 3 := by dsimp [r]; rw [max_def]; split <;> linarith
    have qr : q < 1 + r := by dsimp [r]; linarith [le_max_right (0 : R) (q - 1)]
    obtain ⟨C, hC, hb⟩ := est r r0 rt; let d := (2 : R) ^ q / (2 * 2 ^ r)
    have d0 : 0 <= d := by dsimp [d]; positivity
    have d1 : d < 1 := by
      dsimp [d]; rw [div_lt_one (by positivity)]
      simpa [Real.rpow_add (by norm_num : (0 : R) < 2)] using
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : R) < 2) qr
    refine ⟨4 * C * 2 ^ q * (1 - d)⁻¹, ?_⟩
    filter_upwards [hb, eventually_ge_atTop (1 : R)] with x hx xpos
    have xp : 0 < x := by linarith
    let g (n : ℕ) := s (n + 1) - s n; let bin (n : ℕ) := Nat.log 2 (g n); let T := (A x).image bin
    let bad (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v => ∀ j ∈ Ioo 0 (2 ^ k / 2 : ℕ), ¬ Squarefree (v + j)
    have blk (k : ℕ) : (∑ n ∈ (A x).filter (fun n => bin n = k), (g n : R) ^ q) <= (4 * C * x * 2 ^ q) * d ^ k := by
      let S := (A x).filter (fun n => bin n = k)
      have pk : (2 : R) ^ k * S.card <= 4 * (bad k).card := by exact_mod_cast pack x k
      have cnt : ((2 : R) ^ r) ^ k * ((bad k).card : R) <= C * x := hx k
      have sc : (2 * (2 : R) ^ r) ^ k * S.card <= 4 * C * x := by
        rw [mul_pow]; have tmp := mul_le_mul_of_nonneg_left pk (show 0 <= ((2 : R) ^ r) ^ k by positivity)
        linarith only [show ((2 : R) ^ r) ^ k * ((2 : R) ^ k * S.card) <= ((2 : R) ^ r) ^ k * (4 * (bad k).card) from tmp, cnt]
      have bd : ∀ n ∈ S, (g n : R) ^ q <= 2 ^ q * ((2 : R) ^ q) ^ k := by
        intro n hn; have e : Nat.log 2 (g n) = k := (mem_filter.mp hn).2
        have up := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (g n); rw [e, pow_succ] at up
        apply (Real.rpow_le_rpow (by positivity) (by exact_mod_cast up.le : (g n : R) <= (2 : R) ^ k * 2) hq.le).trans_eq
        rw [Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_natCast_mul (by norm_num : (0 : R) <= 2),
          mul_comm (k : R) q, Real.rpow_mul_natCast (by norm_num)]; ring
      calc _ <= ∑ _n ∈ S, 2 ^ q * ((2 : R) ^ q) ^ k := sum_le_sum bd
        _ = S.card * (2 ^ q * ((2 : R) ^ q) ^ k) := by simp
        _ <= _ := by
          dsimp [d]; rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
          convert mul_le_mul_of_nonneg_right sc (show 0 <= 2 ^ q * ((2 : R) ^ q) ^ k by positivity) using 1 <;> ring
    have tot := sum_le_sum (s := T) (fun k _ => blk k)
    rw [sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem bin hn), ← mul_sum] at tot
    have gm := (summable_geometric_of_lt_one d0 d1).sum_le_tsum T (fun i _ => pow_nonneg d0 i)
    rw [tsum_geometric_of_lt_one d0 d1] at gm
    change 1 / x * (∑ n ∈ A x, (g n : R) ^ q) <= _
    calc _ <= 1 / x * ((4 * C * x * 2 ^ q) * (1 - d)⁻¹) :=
          mul_le_mul_of_nonneg_left (tot.trans (mul_le_mul_of_nonneg_left gm (by positivity))) (by positivity)
      _ = _ := by field_simp
  intro a ha; let g (n : ℕ) := s (n + 1) - s n
  have hg (n : ℕ) : ((g n : ℕ) : R) = (s (n + 1) : R) - s n :=
    Nat.cast_sub ((Nat.nth_strictMono Nat.squarefree_infinite).monotone (Nat.le_succ n))
  let f (x : R) := (1 / x) * ∑ n ∈ A x, (g n : R) ^ a
  suffices h : ∃ β, Tendsto f atTop (𝓝 β) by simpa only [f, hg] using h
  let q := (a + 11 / 3) / 2; have aq : a < q := by dsimp [q]; linarith [ha.2]
  obtain ⟨B, hB⟩ := bounded q (by linarith [ha.1]) (by dsimp [q]; linarith [ha.2])
  choose d hd using gap_freq
  let T (K : ℕ) (x : R) := ∑ k ∈ range K, (1 / x * ((A x).filter fun n => g n = k).card) * (k : R) ^ a
  have tend (K : ℕ) : Tendsto (T K) atTop (𝓝 (∑ k ∈ range K, d k * (k : R) ^ a)) :=
    tendsto_finsetSum _ (fun k _ => (hd k).mul_const _)
  have terr (K : ℕ) (hK : 0 < K) : ∀ᶠ x : R in atTop, |f x - T K x| <= B * (K : R) ^ (a - q) := by
    filter_upwards [hB, eventually_gt_atTop (0 : R)] with x hb hx
    have te : T K x = (1 / x) * ∑ n ∈ (A x).filter (fun n => g n < K), (g n : R) ^ a := by
      unfold T; rw [← trunc_sum (A x) g a K, mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
    let D := (A x).filter (fun n => ¬ g n < K)
    have sp := sum_filter_add_sum_filter_not (A x) (fun n => g n < K) (fun n => (g n : R) ^ a)
    have df : f x - T K x = (1 / x) * ∑ n ∈ D, (g n : R) ^ a := by rw [te]; unfold f; dsimp [D]; rw [← sp, mul_add]; ring
    rw [df, abs_of_nonneg (by positivity)]
    have hKr : (0 : R) < K := by exact_mod_cast hK
    have sb : ∑ n ∈ D, (g n : R) ^ a <= (∑ n ∈ A x, (g n : R) ^ q) * (K : R) ^ (a - q) := by
      rw [sum_mul]
      apply (sum_le_sum (g := fun n => (g n : R) ^ q * (K : R) ^ (a - q)) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
      intro n hn; have h : (K : R) <= g n := by exact_mod_cast (le_of_not_gt (mem_filter.mp hn).2 : K <= g n)
      calc (g n : R) ^ a = (g n : R) ^ q * (g n : R) ^ (a - q) := by rw [← Real.rpow_add (hKr.trans_le h)]; ring_nf
        _ <= _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hKr h (by linarith)) (by positivity)
    change 1 / x * (∑ n ∈ A x, (g n : R) ^ q) <= B at hb
    calc _ <= (1 / x) * ((∑ n ∈ A x, (g n : R) ^ q) * (K : R) ^ (a - q)) := mul_le_mul_of_nonneg_left sb (by positivity)
      _ <= _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb (by positivity)
  apply cauchySeq_tendsto_of_complete; apply Metric.cauchySeq_iff.mpr; intro ε hε
  have lim : Tendsto (fun K : ℕ => B * (K : R) ^ (a - q)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_const_nhds (x := B)).mul
      ((tendsto_rpow_neg_atTop (by linarith : 0 < q - a)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨K, hK, hs⟩ := ((eventually_gt_atTop 0).and (lim.eventually_lt_const (by linarith : 0 < ε / 4))).exists
  obtain ⟨n1, hn1⟩ := Metric.cauchySeq_iff.mp (tend K).cauchySeq (ε / 4) (by linarith)
  obtain ⟨n2, hn2⟩ := eventually_atTop.mp (terr K hK)
  refine ⟨max n1 n2, fun x hx y hy => ?_⟩
  have ht := hn1 x (le_trans (le_max_left _ _) hx) y (le_trans (le_max_left _ _) hy)
  have h1 := hn2 x (le_trans (le_max_right _ _) hx); have h2 := hn2 y (le_trans (le_max_right _ _) hy)
  rw [Real.dist_eq] at ht ⊢; rw [abs_le] at h1 h2; rw [abs_lt] at ht ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, ht.1, ht.2]

end SquarefreeGapGlue

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R1.H1 :=
  SquarefreeGapGlue.erdos_145_R1_H1_of_H2 Erdos145H2Proof.erdos_145_H2
