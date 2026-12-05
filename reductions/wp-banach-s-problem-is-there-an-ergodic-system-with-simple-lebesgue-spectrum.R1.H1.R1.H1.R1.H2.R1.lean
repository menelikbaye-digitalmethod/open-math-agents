import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1
import Mathlib
-- Adapted from OpenAI openai/math @3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0.
namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1
open Set Function MeasureTheory
open scoped ContDiff ComplexConjugate
def H1 : Prop :=
 let U:=UnitAddCircle;let T:=U×U×U;let μ:=AddCircle.haarAddCircle (T:=(1:ℝ));let ν:=μ.prod (μ.prod μ)
 let D:=fun(f g:T→ℂ)=>Real.sqrt (∫x,‖f x-g x‖^2 ∂ν)
 let M:=fun (w:U→U)(k:ℤ)(x:T)=>(x.1+k • w x.2.1,x.2)
 ∀ (n:ℕ)(τ:Fin n→Fin n),
 let S:=fun(v:Fin n→T→ℂ)(p:Fin n→U→ℝ)(V:ℝ→ℝ)(o l u:ℝ)=>∃ (I:Type)(_:Fintype I)(j:I→ℤ)(A:I→U×U→ℂ)(G:I→U→ℝ→ℂ)(t:I→I)(c:I→Fin n)(f:I→C(U,ℝ))(r:ℝ)(h:Periodic V 1),
 Injective j∧(∀ i,j i≠0)∧o≤l∧u≤o+1∧l≤u∧0<r∧ContDiff ℝ ∞ V∧(∀ x∈Icc (l-2*r) (u+2*r),0<deriv V x)∧
 (∀ i, Continuous (A i)∧ContDiff ℝ ∞ (fun y:ℝ×ℝ=>A i (y.1,y.2))∧(∀ x y,‖A i (x,y)‖=‖A i (x,0)‖)∧(∀ a (x:ℝ),x∈Ioc o (o+1)→A i (x,a)=G i a x)∧(∀ a,ContDiff ℝ 2 (G i a))∧Continuous (G i).uncurry∧Continuous (fun y:U×ℝ=>deriv (G i y.1) y.2)∧ContDiff ℝ ∞ (fun y:ℝ×ℝ=>G i y.2 y.1)∧(∀ a,support (G i a)⊆Ioc l u)∧(∀ a x,‖G i a x‖=‖G i 0 x‖)∧j (t i)= -j i∧(∀ y,A (t i) y=conj (A i y))∧(∀ a x,G (t i) a x=conj (G i a x))∧c (t i)=τ (c i)∧(∀ z,0≤f i z)∧Measure.map (fun y:U×U=>j i • (h.lift y.1:U)) ((μ.prod μ).withDensity fun y=>ENNReal.ofReal (‖A i y‖^2))=μ.withDensity (fun z=>ENNReal.ofReal (f i z)))∧
 v=(fun k x=>∑i,if c i=k then A i x.2*fourier (j i) x.1 else 0)∧p=(fun k z=>∑i,if c i=k then f i z else 0)
 ∀ v p V o l u (h:Periodic V 1) (b:Fin n→ℂ), S v p V o l u→Involutive τ→(∀ i,b (τ i)=conj (b i))→∀ (N:ℕ)(e s η κ ζ:ℝ),0<e→0<s→s<1→e≤(s^2/64)^2→0<η→0<κ→0<ζ→(∫z,|(∑i,p i z)-1| ∂μ)<e→
 ∃ f q,∃ W:ℝ→ℝ,∃ (g:Periodic W 1) (l u d:ℝ) (β:Equiv.Perm T) (c:ℤ→₀ℂ),
 let F:=fun x=>∑i,f i x;let P:=fun x=>∑ k∈c.support,c k*F (M (fun y=>(g.lift y:U)) k x)
 S f q W 0 l u∧ContDiff ℝ ∞ W∧MemLp F 2 ν∧MemLp P 2 ν∧0<d∧d<1/8∧d<κ∧d<l∧u<1-d∧(∀ x∈Ioo d (1-d),0<deriv W x)∧Continuous β∧MeasurePreserving β ν ν∧(∀ k:ℤ,k.natAbs≤N→∀ z,dist (β.symm (M (fun y=>(g.lift y:U)) k (β z))) (M (fun y=>(h.lift y:U)) k z)≤ζ)∧D (fun x=>∑i,v i x) (F ∘ β)<e∧D (fun x=>∑i,b i*v i x) (P ∘ β)<η/2∧(∫z,∑i,q i z ∂μ)+1-2*(∫z,Real.sqrt (∑i,q i z) ∂μ)<s^2
def H2 : Prop :=
 let U:=UnitAddCircle;let T:=U×U×U;let μ:=AddCircle.haarAddCircle (T:=(1:ℝ));let ν:=μ.prod (μ.prod μ)
 let D:=fun(f g:T→ℂ)=>Real.sqrt (∫x,‖f x-g x‖^2 ∂ν)
 let M:=fun (w:U→U)(k:ℤ)(x:T)=>(x.1+k • w x.2.1,x.2)
 ∀ (n:ℕ)(τ:Fin n→Fin n),
 let S:=fun(v:Fin n→T→ℂ)(p:Fin n→U→ℝ)(V:ℝ→ℝ)(o l u:ℝ)=>∃ (I:Type)(_:Fintype I)(j:I→ℤ)(A:I→U×U→ℂ)(G:I→U→ℝ→ℂ)(t:I→I)(c:I→Fin n)(f:I→C(U,ℝ))(r:ℝ)(h:Periodic V 1),
 Injective j∧(∀ i,j i≠0)∧o≤l∧u≤o+1∧l≤u∧0<r∧ContDiff ℝ ∞ V∧(∀ x∈Icc (l-2*r) (u+2*r),0<deriv V x)∧
 (∀ i, Continuous (A i)∧ContDiff ℝ ∞ (fun y:ℝ×ℝ=>A i (y.1,y.2))∧(∀ x y,‖A i (x,y)‖=‖A i (x,0)‖)∧(∀ a (x:ℝ),x∈Ioc o (o+1)→A i (x,a)=G i a x)∧(∀ a,ContDiff ℝ 2 (G i a))∧Continuous (G i).uncurry∧Continuous (fun y:U×ℝ=>deriv (G i y.1) y.2)∧ContDiff ℝ ∞ (fun y:ℝ×ℝ=>G i y.2 y.1)∧(∀ a,support (G i a)⊆Ioc l u)∧(∀ a x,‖G i a x‖=‖G i 0 x‖)∧j (t i)= -j i∧(∀ y,A (t i) y=conj (A i y))∧(∀ a x,G (t i) a x=conj (G i a x))∧c (t i)=τ (c i)∧(∀ z,0≤f i z)∧Measure.map (fun y:U×U=>j i • (h.lift y.1:U)) ((μ.prod μ).withDensity fun y=>ENNReal.ofReal (‖A i y‖^2))=μ.withDensity (fun z=>ENNReal.ofReal (f i z)))∧
 v=(fun k x=>∑i,if c i=k then A i x.2*fourier (j i) x.1 else 0)∧p=(fun k z=>∑i,if c i=k then f i z else 0)
 ∀ v p V l u (g:Periodic V 1) d, S v p V 0 l u→Involutive τ→0<d→d<l→u<1-d→(∀ x∈Ioo d (1-d),0<deriv V x)→
 let w:=fun z=>(g.lift z:U);let Y:=U×U;let ν₀:=μ.prod μ
 ∃ (I:Type) (_:Fintype I) (j:I→ℤ) (A:I→Y→ℂ) (t:I→I) (a b:ℝ),
 let Z:=fun x:T=>∑i,A i x.2*fourier (j i) x.1
 let P:=fun (F:T→ℂ)(c:ℤ→₀ℂ)(x:T)=>∑j∈c.support,c j*F (M w j x)
 Injective j∧(∀ i,j i≠0)∧Involutive t∧(∀ i,j (t i)= -j i)∧(∀ i y,A (t i) y=conj (A i y))∧d<a∧a<b∧b<1-d∧(∀ i,Measurable (A i)∧MemLp (A i) 2 ν₀∧support (A i)⊆((fun x:ℝ=>(x:U)) '' Icc a b) ×ˢ univ)∧(∑i,Measure.map (fun y:Y=>j i • w y.1) (ν₀.withDensity fun y=>ENNReal.ofReal (‖A i y‖^2)))=μ∧MemLp Z 2 ν∧∀ s:ℝ,0<s→(∫z,∑i,p i z ∂μ)+1-2*(∫z,Real.sqrt (∑i,p i z) ∂μ)<s^2→D (fun x=>∑i,v i x) Z<s∧∀ (c:ℤ→₀ℂ)(η:ℝ),0<η→∃ k:ℤ→₀ℂ,MemLp (P Z k) 2 ν∧D (P (fun x=>∑i,v i x) c) (P Z k)<η
open OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1 in
theorem main : H1 → H2 → OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1.H2 := by
 classical
 intro pred white
 dsimp only [OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1.H2]
 intro J inst j B G t b L H r W h ⟨inj,nz,inv,idx,amp⟩ hb hL hLH hH hr sm der hB f hf N e s η κ ζ he hs hs1 her hη hκ hζ hflat
 let U:=UnitAddCircle
 let T:=U×U×U
 let g:=Fintype.equivFin J
 let τ:=g ∘ t ∘ g.symm
 let v (k:Fin (Fintype.card J)) (x:T):=B (g.symm k) x.2*fourier (j (g.symm k)) x.1
 let p (k:Fin (Fintype.card J)) (z:U):=f (g.symm k) z
 have sumv (a:J→ℂ) (x:T) : (∑ k,a (g.symm k)*v k x)=∑i,a i*(B i x.2*fourier (j i) x.1) := g.symm.sum_comp (fun i=>a i*(B i x.2*fourier (j i) x.1))
 have sum1 (x:T) : (∑ k,v k x)=∑i,(1:J→ℂ) i*(B i x.2*fourier (j i) x.1) := by simpa using sumv 1 x
 have sump (z:U) : (∑ k,p k z)=∑i,f i z := g.symm.sum_comp (fun i=>f i z)
 have inv' : Involutive τ:=fun i=>by simp [τ,inv (g.symm i)]
 obtain ⟨v',p',V,g',l,u,d,β,c,seed,sm',mf,mp,hd,hd8,hdκ,hdl,hud,hder,hβ,pβ,hclos,hv,hpoly,hsmall⟩:=
   pred _ τ v p W 0 L H h (b ∘ g.symm) (by
    refine ⟨J,inst,j,B,G,t,g,f,r,h,inj,nz,hL,by linarith,hLH,hr,sm,der,?_,?_,?_⟩
    · intro i
      obtain ⟨a,b,c,d,e,f',g',h',i',j',k'⟩:=hB i
      exact ⟨a,b,c,by simpa using d,e,f',g',h',i',j',idx i,amp i,k',by simp [τ],hf i⟩
    · funext k x; simp [v,Equiv.apply_eq_iff_eq_symm_apply]
    · funext k z; simp [p,Equiv.apply_eq_iff_eq_symm_apply]) inv' (fun i=>by simp [τ,hb]) N e s η κ ζ he hs hs1 her hη hκ hζ (by simpa only [sump] using hflat)
 obtain ⟨I,ii,m,A,t',a,b',inj',nz',inv'',idx',amp',hda,hab,hbd,reg,flat,mz,exit⟩:=white _ τ v' p' V l u g' d seed inv' hd hdl hud hder
 obtain ⟨hw,hrec⟩:=exit s hs hsmall
 obtain ⟨k,mk,hk⟩:=hrec c (η/2) (half_pos hη)
 refine ⟨I,ii,m,A,t',V,g',d,a,b',β,k,⟨inj',nz',inv'',idx',amp'⟩,sm',hd,hd8,hdκ,hda,hab,hbd,hder,reg,flat,hβ,pβ,hclos,?_,?_⟩
 · have tri:=physicalDist_triangle (continuous_triple_memLp (continuous_finsetSum Finset.univ (fun i _=>continuous_packet (m:=j i) (hB i).1))) (mf.comp_measurePreserving pβ) (mz.comp_measurePreserving pβ)
   simp only [sum1,Pi.one_apply,one_mul] at hv ⊢
   rw [physicalDist_continuous_comp β hβ pβ] at tri
   exact tri.trans_lt (add_lt_add hv hw)
 · have tri:=physicalDist_triangle (continuous_triple_memLp (continuous_finsetSum Finset.univ (fun i _=>(continuous_const (y:=b i)).mul (continuous_packet (m:=j i) (hB i).1)) )) (mp.comp_measurePreserving pβ) (mk.comp_measurePreserving pβ)
   rw [physicalDist_continuous_comp β hβ pβ] at tri
   simp only [Function.comp_apply,sumv] at hpoly
   simp only [Pi.one_apply,one_mul]
   exact tri.trans_lt ((add_lt_add hpoly hk).trans_eq (add_halves η))
end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1
