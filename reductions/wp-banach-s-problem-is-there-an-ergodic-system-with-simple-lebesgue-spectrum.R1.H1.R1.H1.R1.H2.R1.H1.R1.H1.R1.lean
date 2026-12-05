import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
-- Adapted from OpenAI openai/math @3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0.
namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open Set Function MeasureTheory
open scoped ContDiff ComplexConjugate
def H1 : Prop :=
 let U:=UnitAddCircle;let T:=U×U×U;let G:=Equiv.Perm T;let μ:=AddCircle.haarAddCircle (T:=(1:ℝ));let ν:=μ.prod (μ.prod μ)
 let M:=λ {V:ℝ→ℝ}(h:Periodic V 1)(β:G)(k:ℤ)(x:T)=>β.symm ((β x).1+k • (h.lift (β x).2.1:U),(β x).2)
 ∀(n:ℕ)(τ:Fin n→Fin n),
 let P:=Fin n→U→ℝ;let Z:=Fin n→ℂ;let F:=Fin n→T→ℂ
 let S:=λ(v:F)(p:P)(V:ℝ→ℝ)(o l u:ℝ)=>∃(I:Type)(_:Fintype I)(j:I→ℤ)(A:I→U×U→ℂ)(G:I→U→ℝ→ℂ)(t:I→I)(c:I→Fin n)(f:I→C(U,ℝ))(r:ℝ)(h:Periodic V 1),
 Injective j∧(∀ i,j i≠0)∧o≤l∧u≤o+1∧l≤u∧0<r∧ContDiff ℝ ∞ V∧(∀ x∈Icc (l-2*r) (u+2*r),0<deriv V x)∧
 (∀ i, Continuous (A i)∧ContDiff ℝ ∞ (λ y:ℝ×ℝ=>A i (y.1,y.2))∧(∀ x y,‖A i (x,y)‖=‖A i (x,0)‖)∧(∀ a (x:ℝ),x∈Ioc o (o+1)→A i (x,a)=G i a x)∧(∀ a,ContDiff ℝ 2 (G i a))∧Continuous (G i).uncurry∧Continuous (λ y:U×ℝ=>deriv (G i y.1) y.2)∧ContDiff ℝ ∞ (λ y:ℝ×ℝ=>G i y.2 y.1)∧(∀ a,support (G i a)⊆Ioc l u)∧(∀ a x,‖G i a x‖=‖G i 0 x‖)∧j (t i)= -j i∧(∀ y,A (t i) y=conj (A i y))∧(∀ a x,G (t i) a x=conj (G i a x))∧c (t i)=τ (c i)∧(∀ z,0≤f i z)∧Measure.map (λ y:U×U=>j i • (h.lift y.1:U)) ((μ.prod μ).withDensity λ y=>ENNReal.ofReal (‖A i y‖^2))=μ.withDensity (λ z=>ENNReal.ofReal (f i z)))∧
 v=(λ k x=>∑i,if c i=k then A i x.2*fourier (j i) x.1 else 0)∧p=(λ k z=>∑i,if c i=k then f i z else 0)
 let H:=λ(p:P)=>∫z,Real.sqrt (∑i,p i z) ∂μ
 let m:=λ(p:P)=>∫z,∑i,p i z ∂μ
 ∀ b:Z,Involutive τ→(∀ i,b (τ i)=conj (b i))→∃ C:ℝ,0<C∧
 ∀(α:G)(v₀:F) v p V o l u (h:Periodic V 1),Continuous α→MeasurePreserving α ν ν→(∀ i,Continuous (v₀ i))→S v p V o l u→m p<2→∀(k N:ℕ)(A:U→ℂ)(s d:ℝ),Continuous A→0<s→0<d→d≤1/100→
 let E:=λ(p:P)(A:U→ℂ)(k:ℕ)=>∫z,∑i,p i z*‖A z-(k:ℂ)*b i‖^2 ∂μ
 let D:=λ (v:F)(γ:G)(w:Z)=>Real.sqrt (∫x,‖∑i,w i*(v₀ i x-v i (γ x))‖^2 ∂ν)
 ∃ f q W,∃(g:Periodic W 1)(l u:ℝ)(β:G),∃ B r,S f q W 0 l u∧Continuous B∧E q B (k+1)≤E p A k+C/d∧H p-C*d^2≤H q∧m q< min 2 (m p+s)∧0<r∧r< min s (1/8)∧r<l∧u<1-r∧(∀ x∈Ioo r (1-r),0<deriv W x)∧Continuous β∧MeasurePreserving β ν ν∧(∀ w∈({1,b}:Set Z),D f β w<D v α w+s)∧∀ k:ℤ,k.natAbs≤N→∀ x,dist (M g β k x) (M h α k x)<s
def H2 : Prop :=
 let U:=UnitAddCircle;let T:=U×U×U;let μ:=AddCircle.haarAddCircle (T:=(1:ℝ));let ν:=μ.prod (μ.prod μ)
 let D:=fun(f g:T→ℂ)=>Real.sqrt (∫x,‖f x-g x‖^2 ∂ν)
 let M:=fun (w:U→U)(k:ℤ)(x:T)=>(x.1+k • w x.2.1,x.2)
 ∀ (n:ℕ)(τ:Fin n→Fin n),
 let S:=fun(v:Fin n→T→ℂ)(p:Fin n→U→ℝ)(V:ℝ→ℝ)(o l u:ℝ)=>∃ (I:Type)(_:Fintype I)(j:I→ℤ)(A:I→U×U→ℂ)(G:I→U→ℝ→ℂ)(t:I→I)(c:I→Fin n)(f:I→C(U,ℝ))(r:ℝ)(h:Periodic V 1),
 Injective j∧(∀ i,j i≠0)∧o≤l∧u≤o+1∧l≤u∧0<r∧ContDiff ℝ ∞ V∧(∀ x∈Icc (l-2*r) (u+2*r),0<deriv V x)∧
 (∀ i, Continuous (A i)∧ContDiff ℝ ∞ (fun y:ℝ×ℝ=>A i (y.1,y.2))∧(∀ x y,‖A i (x,y)‖=‖A i (x,0)‖)∧(∀ a (x:ℝ),x∈Ioc o (o+1)→A i (x,a)=G i a x)∧(∀ a,ContDiff ℝ 2 (G i a))∧Continuous (G i).uncurry∧Continuous (fun y:U×ℝ=>deriv (G i y.1) y.2)∧ContDiff ℝ ∞ (fun y:ℝ×ℝ=>G i y.2 y.1)∧(∀ a,support (G i a)⊆Ioc l u)∧(∀ a x,‖G i a x‖=‖G i 0 x‖)∧j (t i)= -j i∧(∀ y,A (t i) y=conj (A i y))∧(∀ a x,G (t i) a x=conj (G i a x))∧c (t i)=τ (c i)∧(∀ z,0≤f i z)∧Measure.map (fun y:U×U=>j i • (h.lift y.1:U)) ((μ.prod μ).withDensity fun y=>ENNReal.ofReal (‖A i y‖^2))=μ.withDensity (fun z=>ENNReal.ofReal (f i z)))∧
 v=(fun k x=>∑i,if c i=k then A i x.2*fourier (j i) x.1 else 0)∧p=(fun k z=>∑i,if c i=k then f i z else 0)
 ∀ v p V o l u (h:Periodic V 1),S v p V o l u→(∀ i,Continuous (v i))∧ContDiff ℝ ∞ V∧
 ∀ (v₀:Fin n→T→ℂ)(β:Equiv.Perm T)(b:Fin n→ℂ)(A:U→ℂ)(k:ℕ)(t:ℝ), (∀ i,Continuous (v₀ i))→ Continuous β→MeasurePreserving β ν ν→ Continuous A→0<k→0<t→
 (∫z,∑i,p i z*‖A z-(k:ℂ)*b i‖^2 ∂μ)<(k:ℝ)^2*t^2→
 let F:=fun x=>∑i,v i x
 ∃ c:ℤ→₀ℂ,let P:=fun x=>∑ j∈c.support,c j*F (M (fun y=>(h.lift y:U)) j x)
 MemLp F 2 ν∧MemLp P 2 ν∧D (fun x=>∑i,b i*v₀ i x) (P ∘ β)<Real.sqrt (∫x,‖∑i,b i*(v₀ i x-v i (β x))‖^2 ∂ν)+t
lemma budget {C a t:ℝ} (hC:0<C) (ha:0<a) (ht:0<t) : ∃ (K:ℕ)(d:ℝ),0<K ∧ 0<d ∧ d≤1/100 ∧ (K:ℝ)*(C*d^2)<a ∧ (K:ℝ)*(C/d)<(K:ℝ)^2*t^2 := by
 obtain ⟨j,hj⟩:=exists_nat_gt (max 10 (max (C/a) (C/t^2)))
 have hj₁ : (10:ℝ)<j:=(le_max_left ..).trans_lt hj
 have hj₂ : C/a<j:=((le_max_left ..).trans (le_max_right ..)).trans_lt hj
 have hj₃ : C/t^2<j:=((le_max_right ..).trans (le_max_right ..)).trans_lt hj
 have hp : (0:ℝ)<j:=by linarith
 have hn : 0<j:=by exact_mod_cast hp
 refine ⟨j^3,1/(j:ℝ)^2,pow_pos hn _,by positivity,?_,?_,?_⟩
 · apply (div_le_div_iff₀ (by positivity) (by norm_num)).2; nlinarith [sq_nonneg ((j:ℝ)-10)]
 · push_cast
   calc
    _ = C/(j:ℝ) := by field_simp
    _ < a := (div_lt_iff₀ hp).2 (by linarith [(div_lt_iff₀ ha).1 hj₂])
 · push_cast
   calc
    _ = (j:ℝ)^5*C := by field_simp
    _ < (j:ℝ)^5*((j:ℝ)*t^2) := mul_lt_mul_of_pos_left ((div_lt_iff₀ (sq_pos_of_pos ht)).1 hj₃) (pow_pos hp 5)
    _ = _ := by ring
theorem main : H1 → H2 → OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
 classical
 intro step exit
 dsimp only [OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1]
 intro n τ v p V o l u h b seed inv hb N e a η κ ζ he ha hη hκ hζ hm
 let U:=UnitAddCircle;let T:=U×U×U;let μ:=AddCircle.haarAddCircle (T:=(1:ℝ))
 let S:=fun(v:Fin n→T→ℂ)(p:Fin n→U→ℝ)(V:ℝ→ℝ)(o l u:ℝ)=>∃ (I:Type)(_:Fintype I)(j:I→ℤ)(A:I→U×U→ℂ)(G:I→U→ℝ→ℂ)(t:I→I)(c:I→Fin n)(f:I→C(U,ℝ))(r:ℝ)(h:Periodic V 1),
 Injective j∧(∀ i,j i≠0)∧o≤l∧u≤o+1∧l≤u∧0<r∧ContDiff ℝ ∞ V∧(∀ x∈Icc (l-2*r) (u+2*r),0<deriv V x)∧
 (∀ i, Continuous (A i)∧ContDiff ℝ ∞ (fun y:ℝ×ℝ=>A i (y.1,y.2))∧(∀ x y,‖A i (x,y)‖=‖A i (x,0)‖)∧(∀ a (x:ℝ),x∈Ioc o (o+1)→A i (x,a)=G i a x)∧(∀ a,ContDiff ℝ 2 (G i a))∧Continuous (G i).uncurry∧Continuous (fun y:U×ℝ=>deriv (G i y.1) y.2)∧ContDiff ℝ ∞ (fun y:ℝ×ℝ=>G i y.2 y.1)∧(∀ a,support (G i a)⊆Ioc l u)∧(∀ a x,‖G i a x‖=‖G i 0 x‖)∧j (t i)= -j i∧(∀ y,A (t i) y=conj (A i y))∧(∀ a x,G (t i) a x=conj (G i a x))∧c (t i)=τ (c i)∧(∀ z,0≤f i z)∧Measure.map (fun y:U×U=>j i • (h.lift y.1:U)) ((μ.prod μ).withDensity fun y=>ENNReal.ofReal (‖A i y‖^2))=μ.withDensity (fun z=>ENNReal.ofReal (f i z)))∧
 v=(fun k x=>∑i,if c i=k then A i x.2*fourier (j i) x.1 else 0)∧p=(fun k z=>∑i,if c i=k then f i z else 0)
 change S v p V o l u at seed
 let ν:=μ.prod (μ.prod μ)
 let m:=fun(q:Fin n→UnitAddCircle→ℝ)=>∫z,∑i,q i z ∂μ
 let H:=fun(q:Fin n→UnitAddCircle→ℝ)=>∫z,Real.sqrt (∑i,q i z) ∂μ
 let E:=fun(q:Fin n→UnitAddCircle→ℝ)(A:UnitAddCircle→ℂ)(k:ℕ)=>∫z,∑i,q i z*‖A z-(k:ℂ)*b i‖^2 ∂μ
 let D:=fun (f:Fin n→T→ℂ)(γ:Equiv.Perm T)(w:Fin n→ℂ)=>Real.sqrt (∫x,‖∑i,w i*(v i x-f i (γ x))‖^2 ∂ν)
 let M:=fun {V:ℝ→ℝ}(h:Periodic V 1)(β:Equiv.Perm T)(k:ℤ)(x:T)=>β.symm ((β x).1+k • (h.lift (β x).2.1:UnitAddCircle),(β x).2)
 let idT:=Equiv.refl T
 obtain ⟨C,hC,advance⟩:=step n τ b inv hb
 obtain ⟨K,d,hK,hd,hd1,loss,gain⟩:=budget hC ha (show 0<η/4 by positivity)
 have hv:∀ i,Continuous (v i):=(exit n τ v p V o l u h seed).1
 let s:=min κ (min e (min a (min ζ (η/4)))) / ((K:ℝ)+1)
 have hs:0<s:=by dsimp [s]; positivity
 have iter (k:ℕ) : ∃ f q W,∃ (g:Periodic W 1)(L U O:ℝ)(β:Equiv.Perm T)(A:UnitAddCircle→ℂ), S f q W O L U ∧ Continuous β ∧ MeasurePreserving β ν ν ∧ Continuous A ∧ m q<2 ∧ m q≤ m p+(k:ℝ)*s ∧ H p-(k:ℝ)*(C*d^2)≤H q ∧ E q A k≤(k:ℝ)*(C/d) ∧ (∀ w∈({1,b}:Set (Fin n→ℂ)),D f β w≤(k:ℝ)*s) ∧ (∀ j:ℤ,j.natAbs≤N→∀ x,dist (M g β j x) (M h idT j x)≤(k:ℝ)*s) ∧ (0<k→∃ r,0<r ∧ r< min s (1/8) ∧ O=0 ∧ r<L ∧ U<1-r ∧ ∀ x∈Ioo r (1-r),0<deriv W x) := by
  induction k with
  | zero =>
   refine ⟨v,p,V,h,l,u,o,idT,fun _=>0,seed,continuous_id,MeasurePreserving.id _,continuous_const,hm,?_,?_,?_,?_,?_,by omega⟩ <;> simp [E,D,idT]
  | succ k ih =>
   obtain ⟨f,q,W,g,L,U,O,α,A,st,cα,mα,cA,m2,ms,hh,en,mv,dyn,_⟩:=ih
   obtain ⟨f',q',W',g',L',U',β,B,r,st',cB,en',hh',ms',hr,hr',hl,hu,hder,cβ,mβ,mv',dyn'⟩:=advance α v f q W O L U g cα mα hv st m2 k N A s d cA hs hd hd1
   change E q' B (k+1)≤E q A k+C/d at en'
   change H q-C*d^2≤H q' at hh'
   change m q'< min 2 (m q+s) at ms'
   refine ⟨f',q',W',g',L',U',0,β,B,st',cβ,mβ,cB,(lt_min_iff.mp ms').1,?_,?_,?_,?_,?_,fun _=>⟨r,hr,hr',rfl,hl,hu,hder⟩⟩
   · push_cast; linarith [(lt_min_iff.mp ms').2]
   · push_cast; linarith
   · push_cast; linarith
   · intro w hw; have hh:D f' β w<D f α w+s:=mv' w hw; push_cast; linarith [mv w hw]
   · intro j hj x; have hdist:dist (M g' β j x) (M g α j x)<s:=dyn' j hj x
     apply (dist_triangle _ (M g α j x) _).trans; push_cast; linarith [dyn j hj x]
 obtain ⟨f,q,W,g,L,U,O,β,B,st,cβ,mβ,cB,_,ms,hh,en,mv,dyn,arc⟩:=iter K
 obtain ⟨r,hr,hr',rfl,hl,hu,hder⟩:=arc hK
 have hKs : (K:ℝ)*s< min κ (min e (min a (min ζ (η/4)))):=by
  dsimp [s]; rw [←mul_div_assoc]; apply (div_lt_iff₀ (by positivity)).2; linarith [show 0< min κ (min e (min a (min ζ (η/4)))) by positivity]
 rcases lt_min_iff.mp hKs with ⟨hKκ,ht⟩
 rcases lt_min_iff.mp ht with ⟨hKe,ht⟩
 rcases lt_min_iff.mp ht with ⟨hKa,ht⟩
 rcases lt_min_iff.mp ht with ⟨hKζ,hKη⟩
 have hKr:(1:ℝ)≤K:=by exact_mod_cast hK
 obtain ⟨_,sm,out⟩:=exit n τ f q W 0 L U g st
 obtain ⟨c,hF,hP,hpred⟩:=out v β b B K (η/4) hv cβ mβ cB hK (by positivity) (en.trans_lt gain)
 refine ⟨f,q,W,g,L,U,r,β,c,st,sm,hF,hP,hr,(lt_min_iff.mp hr').2,?_,hl,hu,hder,cβ,mβ,?_,?_,?_,?_,?_⟩
 · nlinarith [(lt_min_iff.mp hr').1,mul_nonneg (sub_nonneg.mpr hKr) hs.le]
 · intro j hj x; exact (dyn j hj x).trans hKζ.le
 · have h:= (mv 1 (by simp)).trans_lt hKe
   simpa only [D,Pi.one_apply,one_mul,Finset.sum_sub_distrib,Function.comp_apply] using h
 · exact hpred.trans_le (by linarith [mv b (by simp)])
 · change m q < m p+a; linarith
 · change H p-a<H q; linarith
end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
