import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- Adapted from OpenAI openai/math @3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0).
namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open MeasureTheory Set Function Filter
open scoped ContDiff Topology ComplexConjugate FourierTransform
noncomputable section
def H1 : Prop :=
 let U:=UnitAddCircle;let T:=U×U×U;let μ:Measure U:=AddCircle.haarAddCircle;let ν:=μ.prod (μ.prod μ)
let M:=λ{V:ℝ→ℝ}(h:Periodic V 1)(β:Equiv.Perm T)(k:ℤ)(x:T)=>β.symm ((β x).1+k•(h.lift (β x).2.1:U),(β x).2)
∀(n:ℕ),let E:=Fin n;∀(τ:E→E),
let P:=E→U→ℝ
let S:=λ(v:E→T→ℂ)(p:P)(V:ℝ→ℝ) o l u=>∃(I:Type)(_:Fintype I)(j:I→ℤ)(A:I→U×U→ℂ)(G:I→U→ℝ→ℂ)(t:I→I)(c:I→E)(f:I→C(U,ℝ))(r:ℝ)(h:Periodic V 1),
Injective j∧(∀ i,j i≠0)∧o≤l∧u≤o+1∧l≤u∧0<r∧ContDiff ℝ ∞ V∧(∀ x∈Icc (l-2*r) (u+2*r),0<deriv V x)∧
(∀ i,Continuous (A i)∧ContDiff ℝ ∞ (λ y:ℝ×ℝ=>A i (y.1,y.2))∧(∀ x y,‖A i (x,y)‖=‖A i (x,0)‖)∧(∀ a x,x∈Ioc o (o+1)→A i (x,a)=G i a x)∧(∀ a,ContDiff ℝ 2 (G i a))∧Continuous (G i).uncurry∧Continuous (λ y:U×ℝ=>deriv (G i y.1) y.2)∧ContDiff ℝ ∞ (λ y:ℝ×ℝ=>G i y.2 y.1)∧(∀ a,support (G i a)⊆Ioc l u)∧(∀ a x,‖G i a x‖=‖G i 0 x‖)∧j (t i)= -j i∧(∀ y,A (t i) y=conj (A i y))∧(∀ a x,G (t i) a x=conj (G i a x))∧c (t i)=τ (c i)∧(∀ z,0≤f i z)∧Measure.map (λ y:U×U=>j i•(h.lift y.1:U)) ((μ.prod μ).withDensity λ y=>ENNReal.ofReal (‖A i y‖^2))=μ.withDensity (λ z=>ENNReal.ofReal (f i z)))∧
v=(λ k x=>∑i,if c i=k then A i x.2*fourier (j i) x.1 else 0)∧p=(λ k z=>∑i,if c i=k then f i z else 0)
∀(b:E→ℂ),Involutive τ→(∀ i,‖b i‖≤1)→(∀ i,b (τ i)=conj (b i))→∀ v p V o l u (h:Periodic V 1),S v p V o l u→∀(N:ℕ)(s d:ℝ),0<s→0<d→d≤1/100→
let m:=λ(p:P)=>∫z,∑i,p i z ∂μ
m p<2→∃(t:ℕ)(a:ℝ)(q:C(U,ℂ)),(∀ z,‖q z‖≤2)∧0<a∧6*a≤1∧d/2≤t*a^2∧t*a^2≤d∧(∫z,Real.sqrt (∑i,p i z)*‖(∑i,((p i z/(∑j,p j z):ℝ):ℂ)*b i)-q z‖^2 ∂μ)≤d∧∀ e>0,let D:=λ(f g:P)=>∑i,∫z,|f i z-g i z| ∂μ
∃R:ℕ→P→Prop,(∀ k f,R k f→∀ i,Continuous (f i))∧(∃f,R 0 f∧D p f≤e)∧(∀ k<t,∀ f,R k f→∀ᶠ L:ℤ in atTop,∃g,R (k+1) g∧D (λ i z=>f i z*(1+2*a*((b i-q z)*conj (fourier 1 (L • z))).re)) g≤e)∧∀ p',R t p'→∃f W,∃(g:Periodic W 1)(l u r:ℝ)(β:Equiv.Perm T),S f p' W 0 l u∧m p'< min 2 (m p+s)∧0<r∧r< min s (1/8)∧r<l∧u<1-r∧(∀ x∈Ioo r (1-r),0<deriv W x)∧Continuous β∧MeasurePreserving β ν ν∧(∀ i,Real.sqrt (∫x,‖v i x-f i (β x)‖^2 ∂ν)<s)∧(∀ k:ℤ,k.natAbs≤N→∀ x,dist (M g β k x) (M h (Equiv.refl T) k x)<s)

def H2 : Prop :=
 let U:=UnitAddCircle;let μ:Measure U:=AddCircle.haarAddCircle
 ∀ (n t:ℕ),let P:=Fin n→U→ℝ;let D:=λ(f g:P)=>∑i,∫z,|f i z-g i z| ∂μ
 ∀ (p:P)(w:ℤ→P), (∀ i,Continuous (p i))→(∀ l i,Continuous (w l i))→(∀ l i z,|w l i z|≤2)→∀ e>0,∃u>0,∀ R:ℕ→P→Prop,(∀ k f,R k f→∀ i,Continuous (f i))→(∃f,R 0 f∧D p f≤u)→(∀ k<t,∀ f,R k f→∀ᶠ l:ℤ in atTop,∃g,R (k+1) g∧D (λ i z=>f i z*w l i z) g≤u)→∃B:(j:ℕ)→(Fin j→ℤ)→ℤ,∀ L:Fin t→ℤ,(∀ j:Fin t,B j (λ i=>L ⟨i.val,i.isLt.trans j.isLt⟩)<L j)→∃g,R t g∧D (λ i z=>p i z*∏j,w (L j) i z) g≤e
theorem main : H1 → H2 → OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
 classical
 intro A iter
 dsimp only [OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1]
 intro n τ b ht hb hc v p V o l u h hp N s d hs hd hd' hm
 obtain ⟨t,a,q,hq,ha,h6,hlo,hhi,hqe,hA⟩ := A n τ b ht hb hc v p V o l u h hp N s d hs hd hd' hm
 refine ⟨t,a,q,hq,ha,h6,hlo,hhi,hqe,?_⟩
 intro e he
 let w := fun (L:ℤ) (i:Fin n) (z:UnitAddCircle) => 1+2*a*((b i-q z)*conj (fourier 1 (L • z))).re
 have hw l i : Continuous (w l i) := by dsimp [w]; fun_prop
 have hwb L i z : |w L i z| ≤ 2 := by
   have hn : ‖(b i-q z)*conj (fourier 1 (L • z))‖ ≤ 3 := by
     have hf : ‖fourier 1 (L • z)‖=1 := Circle.norm_coe _
     rw [norm_mul,Complex.norm_conj,hf,mul_one]
     exact (norm_sub_le _ _).trans (by linarith [hb i,hq z])
   have hh := Complex.abs_re_le_norm ((b i-q z)*conj (fourier 1 (L • z)))
   have h₁ := (abs_le.mp (hh.trans hn)).1
   have h₂ := (abs_le.mp (hh.trans hn)).2
   rw [abs_le]
   change -2 ≤ 1+2*a*((b i-q z)*conj (fourier 1 (L • z))).re ∧ 1+2*a*((b i-q z)*conj (fourier 1 (L • z))).re ≤ 2
   constructor <;> nlinarith [mul_nonneg ha.le (show 0 ≤ 3+((b i-q z)*conj (fourier 1 (L • z))).re by linarith),mul_nonneg ha.le (show 0 ≤ 3-((b i-q z)*conj (fourier 1 (L • z))).re by linarith)]
 have hpC i : Continuous (p i) := by
   obtain ⟨I,fi,j,A,G,t,c,f,r,h,_,_,_,_,_,_,_,_,hall,_,rfl⟩ := hp
   apply continuous_finsetSum;intro k hk
   by_cases H : c k=i <;> simp only [H,if_true,if_false];exact (f k).continuous;exact continuous_const
 obtain ⟨η,hη,it⟩ := iter n t p w hpC hw hwb e he
 obtain ⟨R,hC,ha₀,hs₁,hout⟩ := hA η hη
 obtain ⟨B,hB⟩ := it R hC ha₀ hs₁
 refine ⟨B,?_⟩; intro L hL
 obtain ⟨g,hg,he'⟩ := hB L hL
 obtain ⟨f,W,H,l,u,r,β,hS,hm',hr,hrs,hrl,hru,hdW,hβ,mp,hv,hjet⟩ := hout g hg
 exact ⟨f,g,W,H,l,u,r,β,hS,hm',hr,hrs,hrl,hru,hdW,hβ,mp,hv,hjet,he'⟩
end
end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
