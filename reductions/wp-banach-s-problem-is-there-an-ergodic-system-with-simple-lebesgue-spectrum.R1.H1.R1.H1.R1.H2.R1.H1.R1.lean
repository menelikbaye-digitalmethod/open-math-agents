import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1
import Mathlib
-- Adapted from OpenAI openai/math @3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0.
namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
 ∀ v p V o l u (h:Periodic V 1) (b:Fin n→ℂ), S v p V o l u→Involutive τ→(∀ i,b (τ i)=conj (b i))→∀ (N:ℕ)(e a η κ ζ:ℝ),0<e→0<a→0<η→0<κ→0<ζ→(∫z,∑i,p i z ∂μ)<2→
 ∃ f q,∃ W:ℝ→ℝ,∃ (g:Periodic W 1) (l u d:ℝ) (β:Equiv.Perm T) (c:ℤ→₀ℂ),
 let F:=fun x=>∑i,f i x;let P:=fun x=>∑ k∈c.support,c k*F (M (fun y=>(g.lift y:U)) k x)
 S f q W 0 l u∧ContDiff ℝ ∞ W∧MemLp F 2 ν∧MemLp P 2 ν∧0<d∧d<1/8∧d<κ∧d<l∧u<1-d∧(∀ x∈Ioo d (1-d),0<deriv W x)∧Continuous β∧MeasurePreserving β ν ν∧(∀ k:ℤ,k.natAbs≤N→∀ z,dist (β.symm (M (fun y=>(g.lift y:U)) k (β z))) (M (fun y=>(h.lift y:U)) k z)≤ζ)∧D (fun x=>∑i,v i x) (F ∘ β)<e∧D (fun x=>∑i,b i*v i x) (P ∘ β)<η/2∧(∫z,∑i,q i z ∂μ)<(∫z,∑i,p i z ∂μ)+a∧(∫z,Real.sqrt (∑i,p i z) ∂μ)-a<(∫z,Real.sqrt (∑i,q i z) ∂μ)
def H2 : Prop :=
 let μ:Measure UnitAddCircle:=AddCircle.haarAddCircle
 ∀ f:UnitAddCircle→ℝ,Continuous f→(∀ x,0≤f x)→∀ e:ℝ,(∫z,|f z-1| ∂μ)<e→(∫z,f z ∂μ)<1+e∧1-e<(∫z,Real.sqrt (f z) ∂μ)
theorem main : H1 → H2 → OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1.H1 := by
 intro pred flat
 dsimp only [OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1.H1]
 intro n τ v p V o l u h b seed inv refl N e s η κ ζ he hs hs1 hes hη hκ hζ hf
 have reg : Continuous (fun z=>∑i,p i z) ∧ ∀ z,0≤∑i,p i z := by
  obtain ⟨I,ii,j,A,G,t,c,f,r,per,inj,nz,lo,hi,lu,hr,sm,der,H,_,rfl⟩:=seed
  constructor
  · apply continuous_finsetSum; intro i _; apply continuous_finsetSum; intro k _; split_ifs <;> fun_prop
  · intro z; apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro k _; split_ifs
    · exact (H k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z
    · rfl
 obtain ⟨hm,hh⟩:=flat _ reg.1 reg.2 e hf
 have hss : s^2<1:=by nlinarith
 have hsmall : e ≤ s^2/64:=by nlinarith [mul_nonneg (show 0 ≤ s^2/64 by positivity) (show 0≤1-s^2/64 by linarith)]
 obtain ⟨f,q,W,g,L,U,d,B,c,H⟩:=pred n τ v p V o l u h b seed inv refl N e e η κ ζ he he hη hκ hζ (by linarith)
 obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,hm',hh'⟩:=H
 exact ⟨f,q,W,g,L,U,d,B,c,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,by linarith⟩
end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1
