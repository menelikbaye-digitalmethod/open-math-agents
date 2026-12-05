import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1
import Mathlib
-- Adapted from OpenAI, openai/math @3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0.
namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1
open Set Function MeasureTheory
open scoped ContDiff ComplexConjugate
def H1 : Prop :=
 let U:=UnitAddCircle
 let Y:=U×U
 let X:=U×Y
 let μ:=AddCircle.haarAddCircle
 let ν:=μ.prod μ
 let ξ:=μ.prod ν
 let amp:=Y→ℂ
 let D:=fun(f g:X→ℂ)=>Real.sqrt (∫x,‖f x-g x‖^2 ∂ξ)
 let T:=fun(v:U→U)(k:ℤ)(x:X)=>(x.1+k • v x.2.1,x.2)
 let w:=fun {I:Type} [Fintype I] (m:I→ℤ)(A:I→amp)(b:I→ℂ)(x:X)=>∑i,b i*(A i x.2*fourier (m i) x.1)
 let M:=fun(v:U→U)(k:ℤ)(A:amp)=>Measure.map (fun y:Y=>k • v y.1) (ν.withDensity fun y=>ENNReal.ofReal (‖A y‖^2))
 let R:=fun {I:Type}(m:I→ℤ)(A:I→amp)(s:I→I)=>Injective m∧(∀ i,m i≠0)∧Involutive s∧(∀ i,m (s i)= -m i)∧∀ i y,A (s i) y=conj (A i y)
 ∀ {I:Type} [Fintype I] (m:I→ℤ)(A:I→amp)(s:I→I), R m A s → ∀ (d l u:ℝ),0≤d→d<1/2→d<l→u<1-d→
 (∀ i,Measurable (A i)∧MemLp (A i) 2 ν∧support (A i) ⊆((fun t:ℝ=>(t:U)) '' Icc l u) ×ˢ univ)→
 ∀ (V:ℝ→ℝ)(p:Periodic V 1),ContDiff ℝ ∞ V→(∀ x∈Ioo d (1-d),0<deriv V x)→
 let v:=fun z=>(p.lift z:U)
 (∑i,M v (m i) (A i))=μ→
 ∀ (h:C(X,ℂ)),(∀ x,conj (h x)=h x)→(∫x,h x ∂ξ)=0→(∀ x,‖h x‖≤1)→∀ (N:ℕ)(e:ℝ),0<e→
 ∃ (J:Type) (_inst:Fintype J) (j:J→ℤ)(B:J→amp)(G:J→U→ℝ→ℂ)(t:J→J)(b:J→ℂ)(L H a r:ℝ)(W:ℝ→ℝ)(q:Periodic W 1)(α:Equiv.Perm X),
 R j B t∧(∀ i,b (t i)=conj (b i))∧0<a∧a < min e (1/8)∧a<L∧L≤H∧H<1-a∧0<r ∧
 ContDiff ℝ ∞ W∧(∀ x∈Ioo a (1-a),0<deriv W x)∧(∀ x∈Icc (L-2*r) (H+2*r),0<deriv W x) ∧
 (∀ i,Continuous (B i)∧ContDiff ℝ ∞ (fun x:ℝ×ℝ=>B i (x.1,x.2))∧(∀ x y,‖B i (x,y)‖=‖B i (x,0)‖)∧(∀ a (x:ℝ),x∈Ioc 0 1→B i (x,a)=G i a x)∧(∀ a,ContDiff ℝ 2 (G i a))∧Continuous (G i).uncurry∧Continuous (fun y:U×ℝ=>deriv (G i y.1) y.2)∧ContDiff ℝ ∞ (fun y:ℝ×ℝ=>G i y.2 y.1)∧(∀ a,support (G i a) ⊆ Ioc L H)∧(∀ a x,‖G i a x‖=‖G i 0 x‖)∧∀ a x,G (t i) a x=conj (G i a x)) ∧
 Continuous α∧MeasurePreserving α ξ ξ ∧
 (∀ k:ℤ,k.natAbs≤N→∀ z,dist (α.symm (T (fun x=>(q.lift x:U)) k (α z))) (T v k z)≤e) ∧
 D (w m A 1) (w j B 1 ∘ α)<e∧D h (w j B b ∘ α)<Real.sqrt (2*d)+e ∧
 ∃ f:J→C(U,ℝ),(∀ i,(∀ z,0≤f i z)∧M (fun z=>(q.lift z:U)) (j i) (B i)=μ.withDensity fun z=>ENNReal.ofReal (f i z))∧(∫z,|(∑i,f i z)-1| ∂μ)<e

def H2 : Prop :=
 let U:=UnitAddCircle
 let Y:=U×U
 let X:=U×Y
 let μ:=AddCircle.haarAddCircle
 let ν:=μ.prod μ
 let ξ:=μ.prod ν
 let amp:=Y→ℂ
 let D:=fun(f g:X→ℂ)=>Real.sqrt (∫x,‖f x-g x‖^2 ∂ξ)
 let T:=fun(v:U→U)(k:ℤ)(x:X)=>(x.1+k • v x.2.1,x.2)
 let w:=fun {I:Type} [Fintype I] (m:I→ℤ)(A:I→amp)(b:I→ℂ)(x:X)=>∑i,b i*(A i x.2*fourier (m i) x.1)
 let M:=fun(v:U→U)(k:ℤ)(A:amp)=>Measure.map (fun y:Y=>k • v y.1) (ν.withDensity fun y=>ENNReal.ofReal (‖A y‖^2))
 let R:=fun {I:Type}(m:I→ℤ)(A:I→amp)(s:I→I)=>Injective m∧(∀ i,m i≠0)∧Involutive s∧(∀ i,m (s i)= -m i)∧∀ i y,A (s i) y=conj (A i y)
 ∀ {J:Type} [Fintype J] (j:J→ℤ)(B:J→amp)(G:J→U→ℝ→ℂ)(t:J→J)(b:J→ℂ)(L H r:ℝ)(W:ℝ→ℝ)(q:Periodic W 1), R j B t→(∀ i,b (t i)=conj (b i))→0≤L→L≤H→H≤1→0<r→ ContDiff ℝ ∞ W→(∀ x∈Icc (L-2*r) (H+2*r),0<deriv W x)→
 (∀ i,Continuous (B i)∧ContDiff ℝ ∞ (fun x:ℝ×ℝ=>B i (x.1,x.2))∧(∀ x y,‖B i (x,y)‖=‖B i (x,0)‖)∧(∀ a (x:ℝ),x∈Ioc 0 1→B i (x,a)=G i a x)∧(∀ a,ContDiff ℝ 2 (G i a))∧Continuous (G i).uncurry∧Continuous (fun y:U×ℝ=>deriv (G i y.1) y.2)∧ContDiff ℝ ∞ (fun y:ℝ×ℝ=>G i y.2 y.1)∧(∀ a,support (G i a) ⊆ Ioc L H)∧(∀ a x,‖G i a x‖=‖G i 0 x‖)∧∀ a x,G (t i) a x=conj (G i a x))→
 let v:=fun z=>(q.lift z:U)
 ∀ f:J→C(U,ℝ),(∀ i,(∀ z,0≤f i z)∧M v (j i) (B i)=μ.withDensity fun z=>ENNReal.ofReal (f i z))→∀ (N:ℕ)(e s η κ ζ:ℝ),0<e→0<s→s<1→e≤(s^2/64)^2→0<η→0<κ→0<ζ→(∫z,|(∑i,f i z)-1| ∂μ)<e→
 ∃ (I:Type) (_:Fintype I)(m:I→ℤ)(A:I→amp)(u:I→I)(V:ℝ→ℝ)(p:Periodic V 1)(d l h:ℝ)(β:Equiv.Perm X)(c:ℤ→₀ℂ),
 let v':=fun z=>(p.lift z:U)
 R m A u∧ContDiff ℝ ∞ V∧0<d∧d<1/8∧d<κ∧d<l∧l<h∧h<1-d∧(∀ x∈Ioo d (1-d),0<deriv V x)∧(∀ i,Measurable (A i)∧MemLp (A i) 2 ν∧support (A i) ⊆((fun x:ℝ=>(x:U)) '' Icc l h) ×ˢ univ)∧(∑i,M v' (m i) (A i))=μ∧Continuous β∧MeasurePreserving β ξ ξ∧(∀ k:ℤ,k.natAbs≤N→∀ z,dist (β.symm (T v' k (β z))) (T v k z)≤ζ)∧D (w j B 1) (w m A 1 ∘ β)<e+s∧D (w j B b) ((fun z=>∑ k∈c.support,c k*w m A 1 (T v' k z)) ∘ β)<η
lemma norm_toLp_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 ν) : ‖hf.toLp f‖^2=∫ x, ‖f x‖^2 ∂ν := by
  calc
    _ = inner ℝ (hf.toLp f) (hf.toLp f) := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, inner ℝ (hf.toLp f x) (hf.toLp f x) ∂ν := L2.inner_def _ _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx,real_inner_self_eq_norm_sq]
lemma physicalDist_eq_norm {f g : (UnitAddCircle × (UnitAddCircle × UnitAddCircle)) → ℂ}
    (hf : MemLp f 2 (AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) (hg : MemLp g 2 (AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) :
    (fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) f g=‖hf.toLp f-hg.toLp g‖ := by
  rw [← hf.toLp_sub hg, ← Real.sqrt_sq (norm_nonneg ((hf.sub hg).toLp (f-g))), norm_toLp_sq]
  rfl
lemma physicalDist_triangle {f g h : (UnitAddCircle × (UnitAddCircle × UnitAddCircle)) → ℂ}
    (hf : MemLp f 2 (AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) (hg : MemLp g 2 (AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) (hh : MemLp h 2 (AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) :
    (fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) f h ≤ (fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) f g+(fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) g h := by
  rw [physicalDist_eq_norm hf hh,physicalDist_eq_norm hf hg,physicalDist_eq_norm hg hh]
  simpa only [dist_eq_norm] using dist_triangle (hf.toLp f) (hg.toLp g) (hh.toLp h)
lemma physicalDist_continuous_comp (α : Equiv.Perm (UnitAddCircle × (UnitAddCircle × UnitAddCircle))) (hc : Continuous α)
    (hm : MeasurePreserving α (AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) (AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) (f g : (UnitAddCircle × (UnitAddCircle × UnitAddCircle)) → ℂ) :
    (fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) (f ∘ α) (g ∘ α)=(fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) f g := by
  dsimp only
  exact congrArg Real.sqrt (hm.integral_comp (hc.measurableEmbedding α.injective) (fun x => ‖f x-g x‖^2))
/-- Packets of arbitrary L² coefficients have the same norm as their coefficients. -/
lemma memLp_packet {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : MemLp A 2 (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) (m : ℤ) : MemLp ((fun (m:ℤ)(A:(UnitAddCircle × UnitAddCircle)→ℂ)(x:(UnitAddCircle × (UnitAddCircle × UnitAddCircle)))=>A x.2*fourier m x.1) m A) 2 (AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) := by
  have hbase : MemLp (fun x : (UnitAddCircle × (UnitAddCircle × UnitAddCircle)) => A x.2) 2 (AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :=
    hA.comp_measurePreserving measurePreserving_snd
  apply hbase.congr_norm
  · exact hbase.aestronglyMeasurable.mul
      (((fourier m).continuous.comp continuous_fst).aestronglyMeasurable)
  · filter_upwards [] with x
    simp only [ norm_mul, fourier_apply, Circle.norm_coe, mul_one]
lemma continuous_packet {m : ℤ} {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : Continuous A) : Continuous ((fun (m:ℤ)(A:(UnitAddCircle × UnitAddCircle)→ℂ)(x:(UnitAddCircle × (UnitAddCircle × UnitAddCircle)))=>A x.2*fourier m x.1) m A) :=
  (hA.comp continuous_snd).mul ((fourier m).continuous.comp continuous_fst)
lemma continuous_triple_memLp {f : (UnitAddCircle × (UnitAddCircle × UnitAddCircle)) → ℂ} (hf : Continuous f) : MemLp f 2 (AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma densityDist_triangle {p q r : UnitAddCircle → ℝ}
    (hp : Integrable p AddCircle.haarAddCircle) (hq : Integrable q AddCircle.haarAddCircle) (hr : Integrable r AddCircle.haarAddCircle) :
    (∫ z, |p z-r z| ∂AddCircle.haarAddCircle) ≤ (∫ z, |p z-q z| ∂AddCircle.haarAddCircle)+(∫ z, |q z-r z| ∂AddCircle.haarAddCircle) := by
  calc
    _ ≤ ∫ z, |p z-q z|+|q z-r z| ∂AddCircle.haarAddCircle :=
      integral_mono (hp.sub hr).abs (((hp.sub hq).abs).add ((hq.sub hr).abs))
        (fun z => abs_sub_le (p z) (q z) (r z))
    _ = _ := integral_add (hp.sub hq).abs (hq.sub hr).abs
variable {ι : Type} [Fintype ι]
lemma memLp_finitePacketVector {m : ι → ℤ} {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, MemLp (A i) 2 (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) : MemLp ((fun {I:Type} [Fintype I] (m:I→ℤ)(A:I→(UnitAddCircle × UnitAddCircle)→ℂ)(x:(UnitAddCircle × (UnitAddCircle × UnitAddCircle)))=>∑i,(fun (m:ℤ)(A:(UnitAddCircle × UnitAddCircle)→ℂ)(x:(UnitAddCircle × (UnitAddCircle × UnitAddCircle)))=>A x.2*fourier m x.1) (m i) (A i) x) m A) 2 (AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) := by
  exact memLp_finsetSum _ (fun i _ => memLp_packet (hA i) (m i))

lemma rawStep (prep:H1) (white:H2) :
 let U:=UnitAddCircle
 let Y:=U×U
 let X:=U×Y
 let μ:=AddCircle.haarAddCircle
 let ν:=μ.prod μ
 let ξ:=μ.prod ν
 let amp:=Y→ℂ
 let D:=fun(f g:X→ℂ)=>Real.sqrt (∫x,‖f x-g x‖^2 ∂ξ)
 let T:=fun(v:U→U)(k:ℤ)(x:X)=>(x.1+k • v x.2.1,x.2)
 let w:=fun {I:Type} [Fintype I] (m:I→ℤ)(A:I→amp)(b:I→ℂ)(x:X)=>∑i,b i*(A i x.2*fourier (m i) x.1)
 let M:=fun(v:U→U)(k:ℤ)(A:amp)=>Measure.map (fun y:Y=>k • v y.1) (ν.withDensity fun y=>ENNReal.ofReal (‖A y‖^2))
 let R:=fun {I:Type}(m:I→ℤ)(A:I→amp)(s:I→I)=>Injective m∧(∀ i,m i≠0)∧Involutive s∧(∀ i,m (s i)= -m i)∧∀ i y,A (s i) y=conj (A i y)
 ∀ {I:Type} [Fintype I] (m:I→ℤ)(A:I→amp)(s:I→I), R m A s → ∀ (d0 l u:ℝ),0≤d0→d0<1/2→d0<l→u<1-d0→
 (∀ i,Measurable (A i)∧MemLp (A i) 2 ν∧support (A i) ⊆((fun t:ℝ=>(t:U)) '' Icc l u) ×ˢ univ)→
 ∀ (V:ℝ→ℝ)(p:Periodic V 1),ContDiff ℝ ∞ V→(∀ x∈Ioo d0 (1-d0),0<deriv V x)→
 let v:=fun z=>(p.lift z:U)
 (∑i,M v (m i) (A i))=μ→
 ∀ (h:C(X,ℂ)),(∀ x,conj (h x)=h x)→(∫x,h x ∂ξ)=0→(∀ x,‖h x‖≤1)→∀ (N:ℕ)(ε η κ ζ:ℝ),0<ε→0<η→0<κ→0<ζ→
 ∃ (I:Type) (_:Fintype I)(m1:I→ℤ)(A1:I→amp)(u:I→I)(V:ℝ→ℝ)(p:Periodic V 1)(d l u1:ℝ)(β:Equiv.Perm X)(c:ℤ→₀ℂ),
 let v':=fun z=>(p.lift z:U)
 R m1 A1 u∧ContDiff ℝ ∞ V∧0<d∧d<1/8∧d<κ∧d<l∧l<u1∧u1<1-d∧(∀ x∈Ioo d (1-d),0<deriv V x)∧(∀ i,Measurable (A1 i)∧MemLp (A1 i) 2 ν∧support (A1 i) ⊆((fun x:ℝ=>(x:U)) '' Icc l u1) ×ˢ univ)∧(∑i,M v' (m1 i) (A1 i))=μ∧Continuous β∧MeasurePreserving β ξ ξ∧(∀ k:ℤ,k.natAbs≤N→∀ z,dist (β.symm (T v' k (β z))) (T v k z)≤ζ)∧D (w m A 1) (w m1 A1 1 ∘ β)<ε∧D h ((fun z=>∑ k∈c.support,c k*w m1 A1 1 (T v' k z)) ∘ β)<Real.sqrt (2*d0)+η := by
 classical
 dsimp only
 intro I fi m A s hR d l u hd hd1 hl hu hA V p hs hv hf h hr hc hb N ε η κ ζ hε hη hκ hζ
 let r := min (ε/8) (1/8)
 have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
 have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
 have hrε : 8*r ≤ ε := by have := min_le_left (ε/8) (1/8:ℝ); dsimp [r]; linarith
 let e := min ((r^2/64)^2) (min (η/4) (min (r/4) (ζ/2)))
 have he : 0<e := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
 have heη : e≤η/4 := (min_le_right _ _).trans (min_le_left _ _)
 have her : e≤r/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
 have heζ : e≤ζ/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
 obtain ⟨J,inst,j,B,G,t,b,L,H,a,R,W,q,α,hRj,hb',ha,_,hL,hLH,hH,hR0,hW,_,hW',hB,hα,hμ,hk,hF,hT,f,hf',hnear⟩ := prep m A s hR d l u hd hd1 hl hu hA V p hs hv hf h hr hc hb N e he
 obtain ⟨γ,hγ,huc⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hα.homeoOfEquivCompactToT2.symm.continuous) (ζ/2) (half_pos hζ)
 obtain ⟨K,ki,m1,A1,s1,V1,p1,d1,l1,u1,β,c,hr1',hs1,dpos,d8,dk,dl,lu,ud,inc,Aok,flat,hβ,hμβ,hk',hF',hT'⟩ := white j B G t b L H R W q hRj hb' (by linarith) hLH (by linarith) hR0 hW hW' hB f hf' N e r (η/2) κ (γ/2) he hr0 hr1 (min_le_left _ _) (half_pos hη) hκ (half_pos hγ) hnear
 let U:=UnitAddCircle
 let X:=U×U×U
 let μ:Measure U:=AddCircle.haarAddCircle
 let ν:=μ.prod μ
 let ξ:=μ.prod ν
 let D:=fun(f g:X→ℂ)=>Real.sqrt (∫x,‖f x-g x‖^2 ∂ξ)
 let w:=fun {I:Type} [Fintype I] (m:I→ℤ)(A:I→U×U→ℂ)(b:I→ℂ)(x:X)=>∑i,b i*(A i x.2*fourier (m i) x.1)
 let T:=fun (k:ℤ)(x:X)=>(x.1+k • (p1.lift x.2.1:U),x.2)
 let new:=w m1 A1 1
 have memw {I:Type} [Fintype I] (m:I→ℤ)(A:I→U×U→ℂ)(ha:∀ i,MemLp (A i) 2 ν):MemLp (w m A 1) 2 ξ := by simpa only [w,Pi.one_apply,one_mul] using memLp_finitePacketVector (m:=m) ha
 have mw:=memw m A (fun i=>(hA i).2.1)
 have mw1:=memw m1 A1 (fun i=>(Aok i).2.1)
 have cont (c:J→ℂ): Continuous (w j B c) := continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_packet (hB i).1))
 have tri (u v z:X→ℂ) (mu:MemLp u 2 ξ) (mv:Continuous v) (mz:MemLp z 2 ξ) : D u (z ∘ (α.trans β)) ≤ D u (v ∘ α)+D v (z ∘ β) := by
   have hh:=physicalDist_triangle mu (continuous_triple_memLp (mv.comp hα)) (mz.comp_measurePreserving (hμβ.comp hμ))
   change D u (z ∘ (α.trans β)) ≤ D u (v ∘ α)+D (v ∘ α) ((z ∘ β) ∘ α) at hh
   rwa [show D (v ∘ α) ((z ∘ β) ∘ α)=D v (z ∘ β) from physicalDist_continuous_comp α hα hμ _ _] at hh
 refine ⟨K,ki,m1,A1,s1,V1,p1,d1,l1,u1,α.trans β,c,hr1',hs1,dpos,d8,dk,dl,lu,ud,inc,Aok,flat,hβ.comp hα,hμβ.comp hμ,?_,?_,?_⟩
 · intro k hkN x
   have h1 := hk k hkN x
   have h2 := huc ((hk' k hkN (α x)).trans_lt (half_lt_self hγ))
   exact (dist_triangle _ _ _).trans ((add_le_add h2.le h1).trans (by linarith))
 · have ht:=tri _ _ _ mw (cont 1) mw1
   exact ht.trans_lt ((add_lt_add hF hF').trans_le (by linarith))
 · have hpcon : Continuous (fun z=>(p1.lift z:U)) := by
     have hy : Continuous p1.lift := isQuotientMap_quotient_mk'.continuous_iff.mpr (by change Continuous (fun x:ℝ=>p1.lift (x:UnitAddCircle)); simpa only [Periodic.lift_coe] using hs1.continuous)
     exact (AddCircle.continuous_mk' 1).comp hy
   have mp (k:ℤ): MeasurePreserving (T k) ξ ξ := by
     let g:=fun y:U×U=>k • (p1.lift y.1:U)
     have hg:Measurable g := ((hpcon.comp continuous_fst).const_smul k).measurable
     have hy := (MeasurePreserving.id ν).skew_product (measurable_snd.add (hg.comp measurable_fst)) (Filter.Eventually.of_forall (fun x => (measurePreserving_add_right μ (g x)).map_eq))
     exact Measure.measurePreserving_swap.comp (hy.comp Measure.measurePreserving_swap)
   have mz:MemLp (fun z=>∑k∈c.support,c k*new (T k z)) 2 ξ := memLp_finsetSum _ (fun k _=>(mw1.comp_measurePreserving (mp k)).const_mul _)
   have ht:=tri _ _ _ (continuous_triple_memLp h.continuous) (cont b) mz
   exact ht.trans_lt ((add_lt_add hT hT').trans_le (by linarith))
open Filter
open scoped Topology
lemma assembleHistory (step : let U := UnitAddCircle
  let X := U × U × U
  let m : Measure U := AddCircle.haarAddCircle
  let μ := m.prod (m.prod m)
  ∀ a : ℕ → C(X,ℂ), (∀ i x, star (a i x) = a i x) → (∀ i, ∫ x, a i x ∂μ = 0) → (∀ i x, ‖a i x‖ ≤ 1) →
  ∀ e : ℕ → ℝ, (∀ i, 0 < e i) → ∃ S : ℕ → Type 1, ∃ (A : ∀ {n}, S n → ℤ → C(X,X)) (p : ∀ {n} (s : S n) k, MeasurePreserving (A s k) μ μ) (v : ∀ {n}, S n → Lp ℂ 2 μ) (c : ∀ {n}, S n → ℕ → ℤ →₀ ℂ),
  let w := fun {n} (s : S n) k => Lp.compMeasurePreserving (A s k) (p s k) (v s)
  Nonempty (S 0) ∧ (∀ n (s : S n), (∀ x, A s 0 x=x) ∧ (∀ i j x, A s (i+j) x=A s i (A s j x)) ∧ Orthonormal ℂ (w s) ∧ (∀ k, inner ℂ ((memLp_const (1:ℂ) : MemLp _ 2 μ).toLp _) (w s k)=0) ∧ ∀ i<n, dist ((a i).toLp 2 μ ℂ) ((c s i).sum fun k b => b • w s k) < e i) ∧
  ∀ n (s : S n) (b : ℝ), 0<b → ∃ t : S (n+1), dist (v s) (v t)<b ∧ (∀ k : ℤ, k.natAbs ≤ n → dist (A s k) (A t k) ≤ b) ∧ ∀ i<n, c t i=c s i) : OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1.H1 := by
  classical
  intro a ha
  let b (n : ℕ) : ℝ := (1/2)^n
  have hb n : 0 < b n := pow_pos (by norm_num) _
  have hs : Summable b := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨S,A,p,v,c,s0,good,next⟩ := step (fun n => a n.unpair.1) (fun _ => ha.1 _) (fun _ => ha.2.1 _) (fun _ => ha.2.2 _) (fun n => b n.unpair.2) (fun _ => hb _)
  let s (n : ℕ) : S n := Nat.rec s0.some (fun j t => (next j t (b j) (hb j)).choose) n
  have hn n := (next n (s n) (b n) (hb n)).choose_spec
  have hc i n (hi : i<n) : c (s n) i = c (s (i+1)) i := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases he : i=n
      · subst i; rfl
      · exact ((hn n).2.2 i (by omega)).trans (ih (by omega))
  refine ⟨fun n => A (s n),fun n => p (s n),fun n => v (s n),fun n => (good n (s n)).1,fun n => (good n (s n)).2.1,?_,cauchySeq_of_dist_le_of_summable b (fun n => (hn n).1.le) hs,?_,?_,?_⟩
  · intro k
    apply (cauchySeq_shift k.natAbs).mp
    apply cauchySeq_of_dist_le_of_summable (fun n => b (n+k.natAbs)) _ ((summable_nat_add_iff k.natAbs).mpr hs)
    intro n
    rw [Nat.succ_add]
    exact (hn (n+k.natAbs)).2.1 k (by omega)
  · exact fun k j => Eventually.of_forall fun n => orthonormal_iff_ite.mp (good n (s n)).2.2.1 k j
  · exact fun k => Eventually.of_forall fun n => (good n (s n)).2.2.2.1 k
  · intro i ε he
    have hz : Tendsto b atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨j,hj⟩ := (hz.eventually (gt_mem_nhds he)).exists
    let k := Nat.pair i j
    refine ⟨c (s (k+1)) k,?_⟩
    filter_upwards [eventually_gt_atTop k] with n hn'
    have hh := (good n (s n)).2.2.2.2 k hn'
    rw [hc k n hn'] at hh
    simpa only [k,Nat.unpair_pair] using hh.le.trans (show b k.unpair.2 ≤ ε by simpa [k] using hj.le)

lemma assembleStates :
 let U:=UnitAddCircle
 let X:=U×U×U
 let m:Measure U:=AddCircle.haarAddCircle
 let μ:=m.prod (m.prod m)
 ∀ (S:Type 1) (A:S → ℤ → C(X,X)) (p:∀ s k,MeasurePreserving (A s k) μ μ) (v:S→Lp ℂ 2 μ) (d:S→ℝ),
 let w:=fun s k=>Lp.compMeasurePreserving (A s k) (p s k) (v s)
 let L:=fun s (c:ℤ→₀ℂ)=>c.sum fun k b=>b • w s k
 (∀ s,(∀ x,A s 0 x=x)∧(∀ i j x,A s (i+j) x=A s i (A s j x))∧Orthonormal ℂ (w s)∧∀ k,inner ℂ ((memLp_const (1:ℂ):MemLp _ 2 μ).toLp _) (w s k)=0)→
 (∀ b:ℝ,0<b→∃ s,d s<b)→
 (∀ (a:C(X,ℂ)),(∀ x,star (a x)=a x)→(∫x,a x ∂μ)=0→(∀ x,‖a x‖≤1)→∀ (s:S) (N:ℕ) (b e κ:ℝ),0<b→0<e→0<κ→∃ t c,d t<κ ∧ dist (v s) (v t)<b ∧ (∀k:ℤ,k.natAbs≤N→dist (A s k) (A t k)≤b) ∧ dist (a.toLp 2 μ ℂ) (L t c)<Real.sqrt (2*d s)+e)→
 (∀ (s:S) (n:ℕ) (a:ℕ→Lp ℂ 2 μ) (c:ℕ→ℤ→₀ℂ) (e:ℕ→ℝ),(∀ i<n,dist (a i) (L s (c i))<e i)→∃ (N:ℕ) (ε:ℝ),0<ε ∧ ∀ t,dist (v s) (v t)<ε→(∀k:ℤ,k.natAbs≤N→dist (A s k) (A t k)≤ε)→∀ i<n,dist (a i) (L t (c i))<e i)→ OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1.H1 := by
 classical
 dsimp only
 intro S A p v d good init step control
 apply assembleHistory
 dsimp only
 intro a hr hm hb e he
 let L:=fun s (c:ℤ→₀ℂ)=>c.sum fun k b=>b • Lp.compMeasurePreserving (A s k) (p s k) (v s)
 let Hist (n:ℕ) := {z:S × (ℕ→ℤ→₀ℂ) // d z.1 < (e n)^2/8 ∧ ∀ i<n,dist ((a i).toLp 2 _ ℂ) (L z.1 (z.2 i))<e i}
 refine ⟨Hist,fun s=>A s.val.1,fun s=>p s.val.1,fun s=>v s.val.1,fun s=>s.val.2,?_,?_,?_⟩
 · obtain ⟨s,hs⟩:=init ((e 0)^2/8) (div_pos (sq_pos_of_pos (he _)) (by norm_num))
   exact ⟨⟨(s,fun _=>0),hs,by omega⟩⟩
 · intro n h
   obtain ⟨z,j,o,cen⟩:=good h.val.1
   exact ⟨z,j,o,cen,h.property.2⟩
 · intro n h b hb'
   obtain ⟨N,ε,hε,hc⟩:=control h.val.1 n (fun i=>(a i).toLp 2 _ ℂ) h.val.2 e h.property.2
   obtain ⟨t,c,hδ,hv,hA,ht⟩:=step (a n) (hr n) (hm n) (hb n) h.val.1 (max n N) (min b ε) (e n/2) ((e (n+1))^2/8) (lt_min hb' hε) (half_pos (he n)) (div_pos (sq_pos_of_pos (he _)) (by norm_num))
   have old:=hc t (hv.trans_le (min_le_right _ _)) (fun k hk=>(hA k (hk.trans (le_max_right _ _))).trans (min_le_right _ _))
   have hsq : Real.sqrt (2*d h.val.1)<e n/2 := (Real.sqrt_lt' (half_pos (he n))).mpr (by nlinarith [h.property.1])
   refine ⟨⟨(t,Function.update h.val.2 n c),hδ,?_⟩,hv.trans_le (min_le_left _ _),fun k hk=>(hA k (hk.trans (le_max_left _ _))).trans (min_le_left _ _),?_⟩
   · intro i hi
     by_cases eq:i=n
     · subst i; simp only [Function.update_self];exact ht.trans (by linarith)
     · simp only [Function.update_of_ne eq];exact old i (by omega)
   · intro i hi
     exact Function.update_of_ne (by omega : i≠n) c h.val.2

lemma finiteControl :
 let U:=UnitAddCircle
 let X:=U×U×U
 let m:Measure U:=AddCircle.haarAddCircle
 let μ:=m.prod (m.prod m)
 ∀ (S:Type 1) (A:S → ℤ → C(X,X)) (p:∀ s k,MeasurePreserving (A s k) μ μ) (v:S→Lp ℂ 2 μ) ,
 let w:=fun s k=>Lp.compMeasurePreserving (A s k) (p s k) (v s)
 let L:=fun s (c:ℤ→₀ℂ)=>c.sum fun k b=>b • w s k
 ∀ (s:S) (n:ℕ) (a:ℕ→Lp ℂ 2 μ) (c:ℕ→ℤ→₀ℂ) (e:ℕ→ℝ),(∀ i<n,dist (a i) (L s (c i))<e i)→∃ (N:ℕ) (ε:ℝ),0<ε ∧ ∀ t,dist (v s) (v t)<ε→(∀k:ℤ,k.natAbs≤N→dist (A s k) (A t k)≤ε)→∀ i<n,dist (a i) (L t (c i))<e i := by
  classical
  dsimp only
  intro S A p v s n a c e hold
  by_contra hh
  push Not at hh
  have hp (n : ℕ) : 0 < (1/2:ℝ)^n := pow_pos (by norm_num) _
  choose t hvt hjt hut using fun n => hh n ((1/2:ℝ)^n) (hp n)
  have hz : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hv : Tendsto (fun n => v (t n)) atTop (𝓝 (v s)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds hε))
    exact ⟨N,fun n hn => by simpa only [dist_comm] using (hvt n).trans (hN n hn)⟩
  have hm (k : ℤ) : Tendsto (fun n => A (t n) k) atTop (𝓝 (A s k)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds hε))
    refine ⟨max N k.natAbs,fun n hn => ?_⟩
    have hh' := hjt n k (le_trans (le_max_right _ _) hn)
    have hh'' : dist (A (t n) k) (A s k) ≤ (1/2:ℝ)^n := by
      simpa only [dist_comm] using hh'
    exact hh''.trans_lt (hN n (le_trans (le_max_left _ _) hn))
  letI : (AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) : Measure (UnitAddCircle×UnitAddCircle×UnitAddCircle)).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hw (k:ℤ) := hv.compMeasurePreservingLp (hm k) (fun j=>p (t j) k) (p s k) (by norm_num)
  have hl (i:ℕ) := tendsto_finsetSum (c i).support (fun k _=>(hw k).const_smul (c i k))
  have het (i:Fin n) := ((tendsto_const_nhds (x:=a i)).dist (hl i)).eventually (gt_mem_nhds (hold i i.isLt))
  obtain ⟨j,hj⟩ := (Filter.eventually_all.mpr het).exists
  obtain ⟨i,hi,hbad⟩:=hut j
  exact (not_lt_of_ge hbad) (hj ⟨i,hi⟩)
open Filter
open scoped ENNReal NNReal Topology BigOperators
section
set_option maxHeartbeats 4000000 in
lemma rawSeed (κ:ℝ) (hκ:0<κ) :
 let U:=UnitAddCircle
 let Y:=U×U
 let X:=U×Y
 let μ:=AddCircle.haarAddCircle
 let ν:=μ.prod μ
 let ξ:=μ.prod ν
 let amp:=Y→ℂ
 let D:=fun(f g:X→ℂ)=>Real.sqrt (∫x,‖f x-g x‖^2 ∂ξ)
 let T:=fun(v:U→U)(k:ℤ)(x:X)=>(x.1+k • v x.2.1,x.2)
 let w:=fun {I:Type} [Fintype I] (m:I→ℤ)(A:I→amp)(b:I→ℂ)(x:X)=>∑i,b i*(A i x.2*fourier (m i) x.1)
 let M:=fun(v:U→U)(k:ℤ)(A:amp)=>Measure.map (fun y:Y=>k • v y.1) (ν.withDensity fun y=>ENNReal.ofReal (‖A y‖^2))
 let R:=fun {I:Type}(m:I→ℤ)(A:I→amp)(s:I→I)=>Injective m∧(∀ i,m i≠0)∧Involutive s∧(∀ i,m (s i)= -m i)∧∀ i y,A (s i) y=conj (A i y)
 ∃ (I:Type) (_:Fintype I)(m1:I→ℤ)(A1:I→amp)(u:I→I)(V:ℝ→ℝ)(p:Periodic V 1)(d l u1:ℝ),
 let v':=fun z=>(p.lift z:U)
 R m1 A1 u∧ContDiff ℝ ∞ V∧0<d∧d<1/8∧d<κ∧d<l∧l<u1∧u1<1-d∧(∀ x∈Ioo d (1-d),0<deriv V x)∧(∀ i,Measurable (A1 i)∧MemLp (A1 i) 2 ν∧support (A1 i) ⊆((fun x:ℝ=>(x:U)) '' Icc l u1) ×ˢ univ)∧(∑i,M v' (m1 i) (A1 i))=μ := by
  classical
  dsimp only
  let periodize (f : ℝ → ℝ) (x : ℝ) : ℝ := ∑ᶠ k : ℤ, f (x + k)
  have periodize_periodic (f : ℝ → ℝ) : Periodic (periodize f) 1 := by
    intro x
    have hh := finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun k : ℤ => f (x + k))
    simpa [periodize, add_comm, add_left_comm, add_assoc] using hh
  have contDiff_periodize {f : ℝ → ℝ}
      (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (periodize f) := by
    classical
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
    obtain ⟨N,hN⟩ := exists_nat_gt (R + |x| + 1)
    let s : Finset ℤ := Finset.Icc (-(N : ℤ)) N
    have hs : ∀ᶠ y in 𝓝 x, support (fun k : ℤ => f (y+k)) ⊆ (s : Set ℤ) := by
      filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
      intro k hk
      have hy' : |y| < |x| + 1 := by
        have := abs_add_le (y-x) x
        have hy'' : |y-x| < 1 := hy
        simpa only [sub_add_cancel] using this.trans_lt (by linarith : |y-x|+|x| < |x|+1)
      have hk' : |y+(k : ℝ)| ≤ R := by
        simpa only [Real.norm_eq_abs] using hR (y+k) (subset_tsupport f hk)
      have hz : |(k : ℝ)| < (N : ℝ) := calc
        |(k : ℝ)| = |(y+k)-y| := by congr 1; ring
        _ ≤ |y+k| + |y| := abs_sub _ _
        _ < ↑N := by linarith
      have hh : -(N : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ ↑N := (abs_le.mp hz.le)
      show k ∈ Finset.Icc (-(N : ℤ)) N
      rw [Finset.mem_Icc]
      exact_mod_cast hh
    have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ∑ k ∈ s, f (y+k)) :=
      ContDiff.sum fun k _ => hf.comp (contDiff_id.add contDiff_const)
    apply hh.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hs] with y hy
    exact finsum_eq_sum_of_support_subset _ hy
  have periodize_eq_on_unit {f : ℝ → ℝ} (hs : support f ⊆ Ioo (0 : ℝ) 1)
      {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : periodize f x = f x := by
    dsimp only [periodize]
    convert finsum_eq_single (fun k : ℤ => f (x+k)) 0 ?_ using 1
    · simp
    · intro k hk
      by_contra hn
      have hh := hs (show x+(k : ℝ) ∈ support f from hn)
      have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [hx.2, hh.1]
      have h2 : (k : ℝ) < (1 : ℝ) := by linarith [hx.1, hh.2]
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < (1 : ℤ) := by exact_mod_cast h2
      omega
  let circleRep (o : ℝ) (z : UnitAddCircle) : ℝ :=
    ((AddCircle.measurableEquivIoc 1 o) z).1
  let flatAmplitude (o l u : ℝ) (D : ℝ → ℝ) (z : UnitAddCircle) : ℂ :=
    ((Icc l u).indicator (fun x => Real.sqrt (|D x|/2)) (circleRep o z) : ℝ)
  let slowVolume : Measure (UnitAddCircle × UnitAddCircle) :=
    AddCircle.haarAddCircle.prod AddCircle.haarAddCircle
  let packetSpectralMeasure (φ : UnitAddCircle → UnitAddCircle) (m : ℤ)
      (A : UnitAddCircle × UnitAddCircle → ℂ) : Measure UnitAddCircle :=
    Measure.map (fun ua : UnitAddCircle × UnitAddCircle => m • φ ua.1)
      (slowVolume.withDensity (fun ua => ENNReal.ofReal (‖A ua‖^2)))
  let phaseHaar : Measure UnitAddCircle := AddCircle.haarAddCircle
  have exists_integer_period_subinterval_above {ψ : ℝ → ℝ} {l u : ℝ}
      (hlu : l < u) (hc : ContinuousOn ψ (Icc l u))
      (hmono : StrictMonoOn ψ (Icc l u)) (B : ℕ) :
      ∃ m : ℕ, B < m ∧ 0 < m ∧ ∃ t ∈ Icc l u, l < t ∧ (m:ℝ)*(ψ t-ψ l) = 1 := by
    have hgap : 0 < ψ u-ψ l := sub_pos.mpr (hmono (left_mem_Icc.mpr hlu.le)
      (right_mem_Icc.mpr hlu.le) hlu)
    obtain ⟨m,hm⟩ := exists_nat_gt (max (1/(ψ u-ψ l)) (B:ℝ))
    have hmB : (B:ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hm
    have hmpos : (0:ℝ) < m := lt_of_le_of_lt (Nat.cast_nonneg B) hmB
    have hmnat : 0 < m := Nat.cast_pos.mp hmpos
    have hsmall : 1/(m:ℝ) < ψ u-ψ l := (one_div_lt hmpos hgap).2
      (lt_of_le_of_lt (le_max_left _ _) hm)
    have hrange : ψ l+1/(m:ℝ) ∈ Icc (ψ l) (ψ u) :=
      ⟨by linarith [one_div_pos.mpr hmpos], by linarith⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hlu.le hc hrange
    have hlt : l < t := by
      by_contra hh
      have htl : t = l := le_antisymm (le_of_not_gt hh) ht.1
      rw [htl] at he
      linarith [one_div_pos.mpr hmpos]
    refine ⟨m,by exact_mod_cast hmB,hmnat,t,ht,hlt,?_⟩
    rw [he]
    calc
      (m:ℝ)*(ψ l+1/(m:ℝ)-ψ l) = (m:ℝ)*(1/(m:ℝ)) := by ring
      _ = 1 := mul_one_div_cancel (ne_of_gt hmpos)
  have measurable_circleRep (o : ℝ) : Measurable (circleRep o) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 o).measurable
  have measurable_flatAmplitude {D : ℝ → ℝ} (hD : Measurable D) (o l u : ℝ) :
      Measurable (flatAmplitude o l u D) :=
    Complex.measurable_ofReal.comp
      (((hD.abs.div_const 2).sqrt.indicator measurableSet_Icc).comp
        (measurable_circleRep o))
  have flatAmplitude_energy (o l u : ℝ) (D : ℝ → ℝ) :
      (fun z => ENNReal.ofReal (‖flatAmplitude o l u D z‖^2)) =
        (ENNReal.ofReal (1/2 : ℝ)) •
          (((Icc l u).indicator (fun x => ENNReal.ofReal |D x|)) ∘ circleRep o) := by
    funext z
    by_cases hz : circleRep o z ∈ Icc l u
    · simp only [flatAmplitude, indicator_of_mem hz, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)),
        Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
      congr 1
      ring
    · simp [flatAmplitude, hz]
  have circleRep_coe {o x : ℝ} (hx : x ∈ Ioc o (o+1)) :
      circleRep o (x : UnitAddCircle) = x := by
    exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hx)
  have map_withDensity_comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      (μ : Measure X) {ζ : X → Y} {w : Y → ℝ≥0∞}
      (hζ : Measurable ζ) (hw : Measurable w) :
      (μ.withDensity (w ∘ ζ)).map ζ = (μ.map ζ).withDensity w := by
    ext s hs
    rw [Measure.map_apply hζ hs, withDensity_apply _ (hζ hs), withDensity_apply _ hs]
    rw [← lintegral_indicator (hζ hs), ← lintegral_indicator hs,
      lintegral_map (hw.indicator hs) hζ]
    apply lintegral_congr
    intro x
    rfl
  have circle_weight_lift {o : ℝ} {q : ℝ → ℝ≥0∞} (hq : Measurable q)
      (hs : Function.support q ⊆ Ioc o (o+1)) :
      (volume.withDensity q).map (fun x : ℝ => (x : UnitAddCircle)) =
        AddCircle.haarAddCircle.withDensity (q ∘ circleRep o) := by
    have he : (volume : Measure ℝ).withDensity q =
        (volume.restrict (Ioc o (o+1))).withDensity
          ((q ∘ circleRep o) ∘ (fun x : ℝ => (x : UnitAddCircle))) := by
      rw [← withDensity_indicator measurableSet_Ioc]
      congr 1
      funext x
      by_cases hx : x ∈ Ioc o (o+1)
      · simp [hx, circleRep_coe hx]
      · have hz : q x = 0 := by by_contra hn; exact hx (hs hn)
        simp [hx, hz]
    rw [he, map_withDensity_comp _ AddCircle.measurable_mk'
      (hq.comp (measurable_circleRep o))]
    congr 1
    simpa [AddCircle.volume_eq_smul_haarAddCircle] using
      (AddCircle.measurePreserving_mk 1 o).map_eq
  have map_jacobian_real {s : Set ℝ} {f D : ℝ → ℝ}
      (hs : MeasurableSet s) (hD : ∀ x ∈ s, HasDerivWithinAt f (D x) s x)
      (hinj : InjOn f s) :
      Measure.map f ((volume.restrict s).withDensity (fun x => ENNReal.ofReal |D x|)) =
        volume.restrict (f '' s) := by
    simpa only [ContinuousLinearMap.det_toSpanSingleton] using
      map_withDensity_abs_det_fderiv_eq_addHaar volume hs.nullMeasurableSet
        (fun x hx => (hD x hx).hasFDerivWithinAt) hinj
  have flat_branch_mod_one {f D : ℝ → ℝ} {l u : ℝ}
      (hlu : l ≤ u) (hfm : Measurable f)
      (hD : ∀ x ∈ Icc l u, HasDerivWithinAt f (D x) (Icc l u) x)
      (hmono : StrictMonoOn f (Icc l u)) (hperiod : f u = f l+1) :
      Measure.map (fun x : ℝ => (f x : UnitAddCircle))
        ((volume.restrict (Icc l u)).withDensity (fun x => ENNReal.ofReal |D x|)) =
        AddCircle.haarAddCircle := by
    have hc : ContinuousOn f (Icc l u) := fun x hx => (hD x hx).continuousWithinAt
    change Measure.map ((fun y : ℝ => (y : UnitAddCircle)) ∘ f) _ = _
    rw [← Measure.map_map (show Measurable (fun y : ℝ => (y : UnitAddCircle)) from
        AddCircle.measurable_mk') hfm,
      map_jacobian_real measurableSet_Icc hD hmono.injOn,
      hc.image_Icc_of_monotoneOn hlu hmono.monotoneOn, hperiod,
      ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    simpa [AddCircle.volume_eq_smul_haarAddCircle] using
      (AddCircle.measurePreserving_mk 1 (f l)).map_eq
  have flat_circle_branch {f D : ℝ → ℝ} {l u o : ℝ}
      {ζ : UnitAddCircle → UnitAddCircle}
      (hlu : l ≤ u) (hfm : Measurable f) (hDm : Measurable D)
      (hD : ∀ x ∈ Icc l u, HasDerivWithinAt f (D x) (Icc l u) x)
      (hmono : StrictMonoOn f (Icc l u)) (hperiod : f u = f l+1)
      (hi : Icc l u ⊆ Ioc o (o+1)) (hζ : Measurable ζ)
      (hζf : ∀ x ∈ Icc l u, ζ (x : UnitAddCircle) = (f x : UnitAddCircle)) :
      (AddCircle.haarAddCircle.withDensity
        (((Icc l u).indicator (fun x => ENNReal.ofReal |D x|)) ∘ circleRep o)).map ζ =
        AddCircle.haarAddCircle := by
    let q : ℝ → ℝ≥0∞ := (Icc l u).indicator (fun x => ENNReal.ofReal |D x|)
    have hq : Measurable q := hDm.abs.ennreal_ofReal.indicator measurableSet_Icc
    have hqs : Function.support q ⊆ Ioc o (o+1) := by
      intro x hx
      apply hi
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    change (AddCircle.haarAddCircle.withDensity (q ∘ circleRep o)).map ζ = _
    rw [← circle_weight_lift hq hqs,
      Measure.map_map hζ AddCircle.measurable_mk']
    calc
      _ = (volume.withDensity q).map (fun x : ℝ => (f x : UnitAddCircle)) := by
        apply Measure.map_congr
        change ∀ᵐ (x : ℝ) ∂volume.withDensity q, ζ (x : UnitAddCircle) = (f x : UnitAddCircle)
        rw [ae_withDensity_iff hq]
        filter_upwards [] with x hx
        exact hζf x (by
          by_contra hn
          exact hx (indicator_of_notMem hn _))
      _ = _ := by
        rw [show volume.withDensity q =
          (volume.restrict (Icc l u)).withDensity (fun x => ENNReal.ofReal |D x|) from
            withDensity_indicator measurableSet_Icc _]
        exact flat_branch_mod_one hlu hfm hD hmono hperiod
  have flatAmplitude_pushforward {f D : ℝ → ℝ} {l u o : ℝ}
      {ζ : UnitAddCircle → UnitAddCircle}
      (hlu : l ≤ u) (hfm : Measurable f) (hDm : Measurable D)
      (hD : ∀ x ∈ Icc l u, HasDerivWithinAt f (D x) (Icc l u) x)
      (hmono : StrictMonoOn f (Icc l u)) (hperiod : f u = f l+1)
      (hi : Icc l u ⊆ Ioc o (o+1)) (hζ : Measurable ζ)
      (hζf : ∀ x ∈ Icc l u, ζ (x : UnitAddCircle) = (f x : UnitAddCircle)) :
      (AddCircle.haarAddCircle.withDensity
        (fun z => ENNReal.ofReal (‖flatAmplitude o l u D z‖^2))).map ζ =
        ENNReal.ofReal (1/2 : ℝ) • AddCircle.haarAddCircle := by
    rw [flatAmplitude_energy, withDensity_smul _
      ((hDm.abs.ennreal_ofReal.indicator measurableSet_Icc).comp (measurable_circleRep o)),
      Measure.map_smul,
      flat_circle_branch hlu hfm hDm hD hmono hperiod hi hζ hζf]
  have frequency_energy_neg {A : UnitAddCircle → ℂ} {ζ : UnitAddCircle → UnitAddCircle}
      (hζ : Measurable ζ) {c : ℝ≥0∞}
      (hpush : (AddCircle.haarAddCircle.withDensity
        (fun z => ENNReal.ofReal (‖A z‖^2))).map ζ = c • AddCircle.haarAddCircle) :
      (AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (‖A z‖^2))).map
        (fun z => -(ζ z)) = c • AddCircle.haarAddCircle := by
    change Measure.map ((fun z : UnitAddCircle => -z) ∘ ζ) _ = _
    rw [← Measure.map_map measurable_neg hζ, hpush,
      Measure.map_smul,
      Measure.map_neg_eq_self]
  have memLp_of_energy_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure ν]
      {F : X → ℂ} {ζ : X → Y} (hF : Measurable F) (hζ : Measurable ζ)
      (he : (μ.withDensity (fun x => ENNReal.ofReal (‖F x‖^2))).map ζ = ν) :
      MemLp F 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).2
    refine ⟨(hF.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs, abs_pow, abs_norm]
    have ht := congrArg (fun η : Measure Y => η univ) he
    simp only [Measure.map_apply hζ MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at ht
    rw [ht]
    exact measure_lt_top ν univ
  have packetSpectrum_first_coeff {A : UnitAddCircle → ℂ} (hA : Measurable A)
      {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ) (m : ℤ) :
      packetSpectralMeasure φ m (fun ua => A ua.1) =
        (AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (‖A z‖^2))).map
          (fun z => m • φ z) := by
    dsimp only [packetSpectralMeasure]
    change Measure.map ((fun z => m • φ z) ∘ Prod.fst)
      (slowVolume.withDensity ((fun z => ENNReal.ofReal (‖A z‖^2)) ∘ Prod.fst)) = _
    rw [← Measure.map_map (show Measurable (fun z => m • φ z) from hφ.const_smul m)
      (show Measurable (Prod.fst : UnitAddCircle × UnitAddCircle → UnitAddCircle) from measurable_fst),
      map_withDensity_comp _ measurable_fst (hA.norm.pow_const 2).ennreal_ofReal,
      measurePreserving_fst.map_eq]
  have coe_circleRep (o : ℝ) (z : UnitAddCircle) :
      (circleRep o z : UnitAddCircle) = z := by
    exact AddCircle.coe_equivIoc (p := 1) (a := o) (y := z)
  have flatAmplitude_support (o l u : ℝ) (D : ℝ → ℝ) :
      Function.support (flatAmplitude o l u D) ⊆
        (fun x : ℝ => (x : UnitAddCircle)) '' Icc l u := by
    intro z hz
    have hi : circleRep o z ∈ Icc l u := by
      by_contra hn
      apply hz
      simp [flatAmplitude, hn]
    exact ⟨circleRep o z, hi, coe_circleRep o z⟩
  have exists_flat_packet_spectra_above {φ : UnitAddCircle → ℝ} {D : ℝ → ℝ}
      {l u o : ℝ} (hφ : Measurable φ) (hDm : Measurable D) (hlu : l < u)
      (hD : ∀ x ∈ Icc l u, HasDerivWithinAt
        (fun y : ℝ => φ (y : UnitAddCircle)) (D x) (Icc l u) x)
      (hmono : StrictMonoOn (fun y : ℝ => φ (y : UnitAddCircle)) (Icc l u))
      (hi : Icc l u ⊆ Ioc o (o+1)) (B : ℕ) :
      ∃ m : ℕ, B < m ∧ 0 < m ∧ ∃ t ∈ Icc l u, l < t ∧
        let A := fun ua : UnitAddCircle × UnitAddCircle =>
          flatAmplitude o l t (fun x => (m:ℝ)*D x) ua.1
        Measurable A ∧ MemLp A 2 slowVolume ∧ (∀ ua, conj (A ua) = A ua) ∧
        packetSpectralMeasure (fun z => (φ z : UnitAddCircle)) (m:ℤ) A =
          ENNReal.ofReal (1/2:ℝ) • phaseHaar ∧
        packetSpectralMeasure (fun z => (φ z : UnitAddCircle)) (-(m:ℤ)) A =
          ENNReal.ofReal (1/2:ℝ) • phaseHaar ∧
        support A ⊆ ((fun x : ℝ => (x : UnitAddCircle)) '' Icc l t) ×ˢ univ := by
    have hc : ContinuousOn (fun y : ℝ => φ (y : UnitAddCircle)) (Icc l u) :=
      fun x hx => (hD x hx).continuousWithinAt
    obtain ⟨m,hmB,hm,t,ht,hlt,hperiod⟩ := exists_integer_period_subinterval_above hlu hc hmono B
    have hs : Icc l t ⊆ Icc l u := Icc_subset_Icc le_rfl ht.2
    have hmpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
    let φc : UnitAddCircle → UnitAddCircle := fun z => (φ z : UnitAddCircle)
    have hφc : Measurable φc := AddCircle.measurable_mk'.comp hφ
    let Ac : UnitAddCircle → ℂ := flatAmplitude o l t (fun x => (m:ℝ)*D x)
    have hAc : Measurable Ac := measurable_flatAmplitude (measurable_const.mul hDm) o l t
    have hp : (AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (‖Ac z‖^2))).map
        (fun z => (m:ℤ) • φc z) = ENNReal.ofReal (1/2:ℝ) • phaseHaar := by
      refine flatAmplitude_pushforward (f := fun x : ℝ => (m:ℝ)*φ (x : UnitAddCircle)) hlt.le
        (measurable_const.mul (hφ.comp AddCircle.measurable_mk')) (measurable_const.mul hDm) ?_ ?_ ?_ ?_ ?_ ?_
      · intro x hx
        exact ((hD x (hs hx)).mono hs).const_mul (m:ℝ)
      · intro x hx y hy hxy
        exact mul_lt_mul_of_pos_left (hmono (hs hx) (hs hy) hxy) hmpos
      · nlinarith
      · exact hs.trans hi
      · exact hφc.const_smul m
      · intro x _
        dsimp only [φc]
        rw [← AddCircle.coe_zsmul,zsmul_eq_mul]
        simp
    have hn := frequency_energy_neg (hφc.const_smul (m:ℤ)) hp
    let : IsFiniteMeasure (ENNReal.ofReal (1/2:ℝ) • phaseHaar) :=
      ⟨by simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]; finiteness⟩
    have hAcLp := memLp_of_energy_map hAc (hφc.const_smul (m:ℤ)) hp
    refine ⟨m,hmB,hm,t,ht,hlt,hAc.comp measurable_fst,
      hAcLp.comp_measurePreserving measurePreserving_fst,?_,?_,?_,?_⟩
    · intro ua
      simp [flatAmplitude]
    · rw [packetSpectrum_first_coeff hAc hφc]
      exact hp
    · rw [packetSpectrum_first_coeff hAc hφc]
      simpa only [Pi.smul_apply,neg_smul] using hn
    · intro ua hua
      exact ⟨flatAmplitude_support o l t _ hua,mem_univ _⟩
  let δ:=min (κ/2) (1/16)
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδ' : δ<1/8 := (min_le_right _ _).trans_lt (by norm_num)
  have hδκ : δ<κ := (min_le_left _ _).trans_lt (by linarith)
  let ξ : ContDiffBump (1/2 : ℝ) := ⟨1/2-δ,1/2-3*δ/4,by linarith,by linarith⟩
  let f:=fun a:ℝ=>ξ a*a
  have hsup : support f ⊆ Ioo (0:ℝ) 1 := by
    intro a ha
    have hx:=subset_tsupport (ξ:ℝ→ℝ) (left_ne_zero_of_mul ha)
    rw [ξ.tsupport_eq] at hx
    change |a-1/2| ≤ 1/2-3*δ/4 at hx
    constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
  let V:=periodize f
  let p:=periodize_periodic f
  have hs : ContDiff ℝ ∞ V := contDiff_periodize (ξ.contDiff.mul contDiff_id) ξ.hasCompactSupport.mul_right
  have he (x:ℝ) (hx:x∈Icc δ (1-δ)) : V x=x := by
    rw [show V x=f x from periodize_eq_on_unit hsup ⟨by linarith [hx.1],by linarith [hx.2]⟩]
    have hh : ξ x=1 := ξ.one_of_mem_closedBall (by change |x-1/2| ≤ 1/2-δ; rw [abs_le]; constructor <;> linarith [hx.1,hx.2])
    simp [f,hh]
  have inc (x:ℝ) (hx:x∈Ioo δ (1-δ)) : deriv V x=1 := by
    have ha : V =ᶠ[𝓝 x] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact he y ⟨hy.1.le,hy.2.le⟩
    rw [ha.deriv_eq]; simp
  let φ:=p.lift
  have hc : Continuous φ := isQuotientMap_quotient_mk'.continuous_iff.mpr (by change Continuous (fun x:ℝ=>p.lift (x:UnitAddCircle)); simpa only [Periodic.lift_coe] using hs.continuous)
  have hv (x : ℝ) (hx : x ∈ Icc (1/4:ℝ) (3/4)) : φ (x:UnitAddCircle)=x := he x ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hd (x:ℝ) (hx:x ∈ Icc (1/4:ℝ) (3/4)) : HasDerivWithinAt (fun y:ℝ=>φ (y:UnitAddCircle)) 1 (Icc (1/4:ℝ) (3/4)) x := by
    have he:=inc x (show x∈Ioo δ (1-δ) by constructor <;> linarith [hx.1,hx.2])
    change HasDerivWithinAt V 1 _ x
    rw [← he]
    exact ((hs.differentiable (by simp)).differentiableAt.hasDerivAt).hasDerivWithinAt
  obtain ⟨m,_,hm,t,ht,hlt,hA,hAL,hAr,hp,hn,hAs⟩ := exists_flat_packet_spectra_above
    hc.measurable (measurable_const : Measurable (fun _ : ℝ => (1:ℝ)))
    (show (1/4:ℝ)<3/4 by norm_num) hd
    (by intro x hx y hy hxy; simpa only [hv x hx,hv y hy] using hxy)
    (show Icc (1/4:ℝ) (3/4) ⊆ Ioc (0:ℝ) (0+1) by intro x hx; constructor <;> linarith [hx.1,hx.2]) 0
  let A := fun ua : UnitAddCircle × UnitAddCircle =>
    flatAmplitude 0 (1/4) t (fun _ => (m:ℝ)*1) ua.1
  have hmz : (m:ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  let j:=fun b:Bool=>if b then (m:ℤ) else -(m:ℤ)
  refine ⟨Bool,inferInstance,j,fun _=>A,Bool.not,V,p,δ,1/4,3/4,⟨?_,?_,?_,?_,?_⟩,hs,hδ,hδ',hδκ,by linarith,by norm_num,by linarith,?_,?_,?_⟩
  · intro b c h; cases b <;> cases c <;> simp [j] at h ⊢ <;> omega
  · intro b; cases b <;> simpa [j] using hmz
  · intro b; cases b <;> rfl
  · intro b; cases b <;> simp [j]
  · intro b y; exact (hAr y).symm
  · intro x hx; rw [inc x hx]; norm_num
  · intro b; refine ⟨hA,hAL,?_⟩; intro ua hua
    obtain ⟨x,hx,hxe⟩ := (hAs hua).1
    exact ⟨⟨x,⟨hx.1,hx.2.trans ht.2⟩,hxe⟩,mem_univ _⟩
  · change (∑ b:Bool, packetSpectralMeasure (fun z=>(φ z:UnitAddCircle)) (j b) A)=phaseHaar
    simp only [j,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true]
    rw [hp,hn,← add_smul]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num



set_option maxHeartbeats 4000000 in
lemma rawOrbit :
 let U:=UnitAddCircle
 let Y:=U×U
 let X:=U×Y
 let μ:=AddCircle.haarAddCircle
 let ν:=μ.prod μ
 let ξ:=μ.prod ν
 let amp:=Y→ℂ
 let D:=fun(f g:X→ℂ)=>Real.sqrt (∫x,‖f x-g x‖^2 ∂ξ)
 let T:=fun(v:U→U)(k:ℤ)(x:X)=>(x.1+k • v x.2.1,x.2)
 let w:=fun {I:Type} [Fintype I] (m:I→ℤ)(A:I→amp)(b:I→ℂ)(x:X)=>∑i,b i*(A i x.2*fourier (m i) x.1)
 let M:=fun(v:U→U)(k:ℤ)(A:amp)=>Measure.map (fun y:Y=>k • v y.1) (ν.withDensity fun y=>ENNReal.ofReal (‖A y‖^2))
 let R:=fun {I:Type}(m:I→ℤ)(A:I→amp)(s:I→I)=>Injective m∧(∀ i,m i≠0)∧Involutive s∧(∀ i,m (s i)= -m i)∧∀ i y,A (s i) y=conj (A i y)
 ∀ {ι:Type} [Fintype ι] (m:ι→ℤ)(A:ι→amp), Injective m → (∀ i,m i ≠ 0) →
 (∀ i, Measurable (A i)) → (∀ i, MemLp (A i) 2 ν) → ∀ v:U→U, Continuous v →
 (∑ i,M v (m i) (A i))=μ → ∀ α:Equiv.Perm X, Continuous α → MeasurePreserving α ξ ξ →
 let F:=fun k:ℤ => w m A 1 ∘ T v k ∘ α
 ∃ hf:∀ k, MemLp (F k) 2 ξ, (∀ k, (∫ x,F k x ∂ξ)=0) ∧ Orthonormal ℂ (fun k=>(hf k).toLp (F k)) := by
  classical
  dsimp only
  intro ι inst m A hm hn hAm hA v hv flat α hα hmp
  let slowVolume : Measure (UnitAddCircle × UnitAddCircle) :=
    AddCircle.haarAddCircle.prod AddCircle.haarAddCircle
  let TripleTorus := UnitAddCircle × UnitAddCircle × UnitAddCircle
  let packet (m : ℤ) (A : UnitAddCircle × UnitAddCircle → ℂ) (x : TripleTorus) : ℂ :=
    A x.2 * fourier m x.1
  let finitePacketVector (m : ι → ℤ) (A : ι → UnitAddCircle × UnitAddCircle → ℂ)
      (x : TripleTorus) : ℂ := ∑ i, packet (m i) (A i) x
  let tripleVolume : Measure TripleTorus := AddCircle.haarAddCircle.prod slowVolume
  have memLp_packet {A : UnitAddCircle × UnitAddCircle → ℂ}
      (hA : MemLp A 2 slowVolume) (m : ℤ) : MemLp (packet m A) 2 tripleVolume := by
    have hbase : MemLp (fun x : TripleTorus => A x.2) 2 tripleVolume :=
      hA.comp_measurePreserving measurePreserving_snd
    apply hbase.congr_norm
    · exact hbase.aestronglyMeasurable.mul
        (((fourier m).continuous.comp continuous_fst).aestronglyMeasurable)
    · filter_upwards [] with x
      simp only [packet, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have integral_fourier_pair (m k : ℤ) :
      (∫ θ : UnitAddCircle, starRingEnd ℂ (fourier m θ)*fourier k θ
        ∂AddCircle.haarAddCircle) = if m = k then 1 else 0 := by
    have hh := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1:ℝ)))) m k
    rw [ContinuousMap.inner_toLp] at hh
    simpa only [RCLike.inner_apply,mul_comm] using hh
  have packet_integral_zero {A : UnitAddCircle × UnitAddCircle → ℂ}
      (hA : MemLp A 2 slowVolume) {m : ℤ} (hm : m ≠ 0) :
      (∫ x, packet m A x ∂tripleVolume) = 0 := by
    rw [integral_prod_symm _ ((memLp_packet hA m).integrable (by norm_num))]
    have he (ua : UnitAddCircle × UnitAddCircle) :
        (∫ θ : UnitAddCircle, packet m A (θ,ua) ∂AddCircle.haarAddCircle) = 0 := by
      simp only [packet,integral_const_mul]
      have hp := integral_fourier_pair 0 m
      simp only [fourier_zero, map_one, one_mul,
        if_neg (Ne.symm hm)] at hp
      rw [hp, mul_zero]
    simp_rw [he]
    simp
  have finitePacket_integral_zero {m : ι → ℤ} (hm : ∀ i, m i ≠ 0)
      {A : ι → UnitAddCircle × UnitAddCircle → ℂ} (hA : ∀ i, MemLp (A i) 2 slowVolume) :
      (∫ x, finitePacketVector m A x ∂tripleVolume) = 0 := by
    change (∫ x, ∑ i, packet (m i) (A i) x ∂tripleVolume) = 0
    rw [integral_finsetSum _
      (fun i _ => (memLp_packet (hA i) (m i)).integrable (by norm_num))]
    simp_rw [packet_integral_zero (hA _) (hm _)]
    simp
  let twistIter (φ : UnitAddCircle → UnitAddCircle) (n : ℤ) (x : TripleTorus) : TripleTorus :=
    (x.1+n • φ x.2.1,x.2)
  have packet_twistIter (φ : UnitAddCircle → UnitAddCircle) (n m : ℤ)
      (A : UnitAddCircle × UnitAddCircle → ℂ) (x : TripleTorus) :
      packet m A (twistIter φ n x) = fourier n (m • φ x.2.1) * packet m A x := by
    change A x.2 * fourier m (x.1+n • φ x.2.1) =
      fourier n (m • φ x.2.1)*(A x.2*fourier m x.1)
    simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul,smul_smul]
    rw [mul_comm n m]
    ring
  have finitePacket_twist (φ : UnitAddCircle → UnitAddCircle) (m : ι → ℤ)
      (A : ι → UnitAddCircle × UnitAddCircle → ℂ) (n : ℤ) (x : TripleTorus) :
      finitePacketVector m A (twistIter φ n x) =
        finitePacketVector m (fun i ua => fourier n (m i • φ ua.1) * A i ua) x := by
    apply Finset.sum_congr rfl
    intro i _
    rw [packet_twistIter]
    dsimp only [packet]
    ring
  have memLp_frequency_mul {X : Type} [MeasurableSpace X] {ν : Measure X}
      {A : X → ℂ} (hA : MemLp A 2 ν) {ζ : X → UnitAddCircle}
      (hζ : Measurable ζ) (n : ℤ) :
      MemLp (fun x => fourier n (ζ x)*A x) 2 ν := by
    apply hA.congr_norm
    · exact (((fourier n).continuous.measurable.comp hζ).aestronglyMeasurable).mul
        hA.aestronglyMeasurable
    · filter_upwards [] with x
      simp only [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  have integral_packet_pair_L2 {A B : UnitAddCircle × UnitAddCircle → ℂ}
      (hA : MemLp A 2 slowVolume) (hB : MemLp B 2 slowVolume) (m k : ℤ) :
      (∫ x : TripleTorus, starRingEnd ℂ (packet m A x)*packet k B x ∂tripleVolume) =
        if m = k then ∫ ua, starRingEnd ℂ (A ua)*B ua ∂slowVolume else 0 := by
    have hi : Integrable (fun x : TripleTorus =>
        starRingEnd ℂ (packet m A x)*packet k B x) tripleVolume :=
      (memLp_packet hA m).star.integrable_mul (memLp_packet hB k)
    rw [MeasureTheory.integral_prod_symm _ hi]
    have he (ua : UnitAddCircle × UnitAddCircle) :
        (∫ θ : UnitAddCircle, starRingEnd ℂ (packet m A (θ,ua))*packet k B (θ,ua)
          ∂AddCircle.haarAddCircle) =
        (starRingEnd ℂ (A ua)*B ua)*(if m = k then 1 else 0) := by
      simp only [packet,map_mul]
      have hr (θ : UnitAddCircle) :
          starRingEnd ℂ (A ua)*starRingEnd ℂ (fourier m θ)*(B ua*fourier k θ) =
          (starRingEnd ℂ (A ua)*B ua)*(starRingEnd ℂ (fourier m θ)*fourier k θ) := by ring
      simp_rw [hr]
      rw [integral_const_mul,integral_fourier_pair]
    simp_rw [he]
    split_ifs <;> simp
  have finitePacket_inner {m : ι → ℤ} (hm : Injective m)
      {A B : ι → UnitAddCircle × UnitAddCircle → ℂ}
      (hA : ∀ i, MemLp (A i) 2 slowVolume) (hB : ∀ i, MemLp (B i) 2 slowVolume) :
      (∫ x, conj (finitePacketVector m A x)*finitePacketVector m B x ∂tripleVolume) =
        ∑ i, ∫ x, conj (A i x)*B i x ∂slowVolume := by
    classical
    have hi i j : Integrable (fun x => conj (packet (m i) (A i) x)*packet (m j) (B j) x) tripleVolume :=
      (memLp_packet (hA i) (m i)).star.integrable_mul (memLp_packet (hB j) (m j))
    simp only [finitePacketVector,map_sum,Finset.sum_mul,Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi j i))]
    simp_rw [integral_finsetSum _ (fun j _ => hi j _),integral_packet_pair_L2 (hA _) (hB _)]
    simp only [hm.eq_iff]
    simp
  have normSq_complex (z : ℂ) : starRingEnd ℂ z*z = (‖z‖^2 : ℝ) := by
    simp only [Complex.conj_mul',Complex.ofReal_pow]
  have finitePacket_correlation {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
      {m : ι → ℤ} (hm : Injective m) {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
      (hA : ∀ i, MemLp (A i) 2 slowVolume) (n : ℤ) :
      (∫ x, conj (finitePacketVector m A x) * finitePacketVector m A (twistIter φ n x)
        ∂tripleVolume) =
        ∑ i, ∫ ua, fourier n (m i • φ ua.1) * (‖A i ua‖^2 : ℝ) ∂slowVolume := by
    simp_rw [finitePacket_twist]
    have hB : ∀ i, MemLp (fun ua => fourier n (m i • φ ua.1) * A i ua) 2 slowVolume :=
      fun i => memLp_frequency_mul (hA i) ((hφ.comp measurable_fst).const_smul (m i)) n
    rw [finitePacket_inner hm hA hB]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [] with ua
    rw [show conj (A i ua) * (fourier n (m i • φ ua.1) * A i ua) =
      fourier n (m i • φ ua.1) * (conj (A i ua) * A i ua) by ring, normSq_complex]
  let packetSpectralMeasure (φ : UnitAddCircle → UnitAddCircle) (m : ℤ)
      (A : UnitAddCircle × UnitAddCircle → ℂ) : Measure UnitAddCircle :=
    Measure.map (fun ua : UnitAddCircle × UnitAddCircle => m • φ ua.1)
      (slowVolume.withDensity (fun ua => ENNReal.ofReal (‖A ua‖^2)))
  let energyWeight {X : Type} (F : X → ℂ) (x : X) : ℝ≥0∞ :=
    ENNReal.ofReal (‖F x‖ ^ 2)
  have finite_energy_measure {X : Type} [MeasurableSpace X] {μ : Measure X} {F : X → ℂ}
      (hF : MemLp F 2 μ) : IsFiniteMeasure (μ.withDensity (energyWeight F)) := by
    apply isFiniteMeasure_withDensity
    have hf := (hasFiniteIntegral_iff_norm _).1
      (hF.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).hasFiniteIntegral
    simpa only [energyWeight,Real.norm_eq_abs,abs_pow,abs_norm] using hf.ne
  have packetSpectralMeasure_finite {φ : UnitAddCircle → UnitAddCircle} (m : ℤ)
      {A : UnitAddCircle × UnitAddCircle → ℂ} (hA : MemLp A 2 slowVolume) :
      IsFiniteMeasure (packetSpectralMeasure φ m A) := by
    let := finite_energy_measure hA
    exact Measure.isFiniteMeasure_map (slowVolume.withDensity (energyWeight A)) _
  have packet_correlation_L2 {A : UnitAddCircle × UnitAddCircle → ℂ}
      (hA : MemLp A 2 slowVolume) {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
      (m n : ℤ) :
      (∫ x : TripleTorus, starRingEnd ℂ (packet m A x)*
        packet m A (twistIter φ n x) ∂tripleVolume) =
      ∫ ua : UnitAddCircle × UnitAddCircle,
        fourier n (m • φ ua.1)*(‖A ua‖^2 : ℝ) ∂slowVolume := by
    let B : UnitAddCircle × UnitAddCircle → ℂ :=
      fun ua => fourier n (m • φ ua.1)*A ua
    have hB : MemLp B 2 slowVolume := memLp_frequency_mul hA
      ((hφ.comp measurable_fst).const_smul m) n
    have he : ∀ x, packet m A (twistIter φ n x) = packet m B x := by
      intro x
      rw [packet_twistIter]
      dsimp [packet,B]
      ring
    simp_rw [he]
    rw [integral_packet_pair_L2 hA hB,if_pos rfl]
    apply integral_congr_ae
    filter_upwards [] with ua
    dsimp only [B]
    rw [show starRingEnd ℂ (A ua)*(fourier n (m • φ ua.1)*A ua) =
      fourier n (m • φ ua.1)*(starRingEnd ℂ (A ua)*A ua) by ring,normSq_complex]
  have packet_spectral_moment_L2 {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
      {A : UnitAddCircle × UnitAddCircle → ℂ} (hAm : Measurable A)
      (hA : MemLp A 2 slowVolume) (m n : ℤ) :
      (∫ z, fourier n z ∂packetSpectralMeasure φ m A) =
        ∫ x : TripleTorus, starRingEnd ℂ (packet m A x)*
          packet m A (twistIter φ n x) ∂tripleVolume := by
    rw [packet_correlation_L2 hA hφ]
    dsimp only [packetSpectralMeasure]
    erw [integral_map ((hφ.comp measurable_fst).const_smul m).aemeasurable
      (fourier n).continuous.aestronglyMeasurable]
    erw [integral_withDensity_eq_integral_toReal_smul
      (hAm.norm.pow_const 2).ennreal_ofReal (by filter_upwards [] with ua; finiteness)]
    apply integral_congr_ae
    filter_upwards [] with ua
    simp only [Function.comp_apply,Pi.smul_apply]
    rw [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,mul_comm]
  have integral_fourier_haar (n : ℤ) :
      (∫ z : UnitAddCircle, fourier n z ∂AddCircle.haarAddCircle) =
        if n = 0 then 1 else 0 := by
    have hh := integral_fourier_pair 0 n
    simpa only [fourier_zero, map_one, one_mul, eq_comm] using hh
  have twistIter_add (φ : UnitAddCircle → UnitAddCircle) (n k : ℤ) (x : TripleTorus) :
      twistIter φ (n+k) x = twistIter φ n (twistIter φ k x) := by
    dsimp [twistIter]
    simp only [add_zsmul]
    congr 1
    abel
  have memLp_finitePacketVector {m : ι → ℤ} {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
      (hA : ∀ i, MemLp (A i) 2 slowVolume) : MemLp (finitePacketVector m A) 2 tripleVolume := by
    exact memLp_finsetSum _ (fun i _ => memLp_packet (hA i) (m i))
  let g:=finitePacketVector m A
  let S:=twistIter v
  have mp (k:ℤ): MeasurePreserving (S k) tripleVolume tripleVolume := by
    let t:=fun y:UnitAddCircle×UnitAddCircle=>k • v y.1
    have ht:Measurable t := ((hv.comp continuous_fst).const_smul k).measurable
    have hy := (MeasurePreserving.id slowVolume).skew_product (measurable_snd.add (ht.comp measurable_fst)) (Eventually.of_forall (fun x => (measurePreserving_add_right AddCircle.haarAddCircle (t x)).map_eq))
    exact Measure.measurePreserving_swap.comp (hy.comp Measure.measurePreserving_swap)
  have emb (k:ℤ) : MeasurableEmbedding (S k) := by
    have hc : Continuous (S k) := (continuous_fst.add (((hv.comp continuous_fst).comp continuous_snd).const_smul k)).prodMk continuous_snd
    apply hc.measurableEmbedding
    intro x y h
    have h':=congrArg (S (-k)) h
    simpa only [S,← twistIter_add,neg_add_cancel,twistIter,zero_smul,add_zero] using h'
  let F:=fun k:ℤ => g ∘ S k ∘ α
  have hf (k:ℤ) : MemLp (F k) 2 tripleVolume := (memLp_finitePacketVector (m:=m) hA).comp_measurePreserving ((mp k).comp hmp)
  simp only [Pi.one_apply,one_mul]
  change ∃ h:∀ k,MemLp (F k) 2 tripleVolume, _
  refine ⟨hf,?_,orthonormal_iff_ite.mpr ?_⟩
  · intro k
    exact (((mp k).comp hmp).integral_comp ((emb k).comp (hα.measurableEmbedding α.injective)) g).trans (finitePacket_integral_zero hn hA)
  have mom (n:ℤ) : (∫ x,conj (g x)*g (S n x) ∂tripleVolume)=if n=0 then 1 else 0 := by
    have hh:=integral_fourier_haar n
    change (∑ i,packetSpectralMeasure v (m i) (A i))=AddCircle.haarAddCircle at flat
    rw [←flat,integral_finsetSum_measure] at hh
    · rw [finitePacket_correlation hv.measurable hm hA]
      convert hh using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [packet_spectral_moment_L2 hv.measurable (hAm i) (hA i), packet_correlation_L2 (hA i) hv.measurable]
    · intro i _
      let := packetSpectralMeasure_finite (φ:=v) (m i) (hA i)
      exact (fourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro i j
  rw [L2.inner_def]
  have h := ((mp i).comp hmp).integral_comp ((emb i).comp (hα.measurableEmbedding α.injective)) (fun x=>conj (g x)*g (S (j-i) x))
  calc
    _ = ∫ x, conj (g (S i (α x)))*g (S (j-i) (S i (α x))) ∂tripleVolume := by
      apply integral_congr_ae
      filter_upwards [(hf i).coeFn_toLp,(hf j).coeFn_toLp] with x hx hy
      change inner ℂ ((hf i).toLp (F i) x) ((hf j).toLp (F j) x) = _
      rw [hx,hy,RCLike.inner_apply]
      change F j x * conj (F i x) = conj (F i x) * g (twistIter v (j-i) (twistIter v i (α x)))
      rw [← twistIter_add,sub_add_cancel,mul_comm]
      rfl
    _ = _ := h.trans (by simpa only [sub_eq_zero,eq_comm] using mom (j-i))


end
open Function Filter MeasureTheory Set
open scoped ComplexConjugate Topology ContDiff
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1.H1 := by
  classical
  intro prep white
  let U:=UnitAddCircle
  let Y:=U×U
  let X:=U×Y
  let μ : Measure U :=AddCircle.haarAddCircle
  let ν:=μ.prod μ
  let ξ:=μ.prod ν
  let amp:=Y→ℂ
  let D:=fun(f g:X→ℂ)=>Real.sqrt (∫x,‖f x-g x‖^2 ∂ξ)
  let T:=fun(v:U→U)(k:ℤ)(x:X)=>(x.1+k • v x.2.1,x.2)
  let w:=fun {I:Type} [Fintype I] (m:I→ℤ)(A:I→amp)(b:I→ℂ)(x:X)=>∑i,b i*(A i x.2*fourier (m i) x.1)
  let M:=fun(v:U→U)(k:ℤ)(A:amp)=>Measure.map (fun y:Y=>k • v y.1) (ν.withDensity fun y=>ENNReal.ofReal (‖A y‖^2))
  let R:=fun {I:Type}(m:I→ℤ)(A:I→amp)(s:I→I)=>Injective m∧(∀ i,m i≠0)∧Involutive s∧(∀ i,m (s i)= -m i)∧∀ i y,A (s i) y=conj (A i y)
  let C0 := Equiv.Perm X × (U→U) × (X→ℂ) × ℝ
  let Valid := fun (z:C0) => ∃ (I:Type) (_:Fintype I) (m:I→ℤ) (P:I→amp) (s:I→I) (V:ℝ→ℝ) (p:Periodic V 1) (l u:ℝ), R m P s ∧ ContDiff ℝ ∞ V ∧ 0<z.2.2.2 ∧ z.2.2.2<1/8 ∧ z.2.2.2<l ∧ u<1-z.2.2.2 ∧ (∀ x∈Ioo z.2.2.2 (1-z.2.2.2),0<deriv V x) ∧ (∀ i,Measurable (P i)∧MemLp (P i) 2 ν∧support (P i) ⊆((fun t:ℝ=>(t:U)) '' Icc l u) ×ˢ univ) ∧ (∑ i,M z.2.1 (m i) (P i))=μ ∧ z.2.1=(fun x=>(p.lift x:U)) ∧ z.2.2.1=w m P 1
  let S := ULift.{1} {z:C0 // Continuous z.1 ∧ MeasurePreserving z.1 ξ ξ ∧ Valid z}
  let Z (s:S) : C0 := s.down.val
  let α (s:S) := (Z s).1
  let v (s:S) := (Z s).2.1
  let g (s:S) := (Z s).2.2.1
  let d (s:S) := (Z s).2.2.2
  have hc (s:S) : Continuous (α s) := s.down.property.1
  have hp (s:S) : MeasurePreserving (α s) ξ ξ := s.down.property.2.1
  let E (s:S) : X ≃ₜ X := (hc s).homeoOfEquivCompactToT2
  have hi (s:S) : Continuous (α s).symm := (E s).symm.continuous
  have him (s:S) : MeasurePreserving (α s).symm ξ ξ := MeasurePreserving.symm (E s).toMeasurableEquiv (hp s)
  have cv (s:S) : Continuous (v s) := by
    obtain ⟨I,inst,m,P,r,V,p,l,u,hr,hs,hd,h8,hl,hu,hv,hP,flat,eqv,eqg⟩:=s.down.property.2.2
    change v s = _ at eqv
    rw [eqv]
    exact (AddCircle.continuous_mk' 1).comp ((show Continuous p.lift from isQuotientMap_quotient_mk'.continuous_iff.mpr (by change Continuous (fun x:ℝ=>p.lift (x:U)); simpa only [Periodic.lift_coe] using hs.continuous)))
  let A (s:S) (k:ℤ) : C(X,X) := ⟨(α s).symm ∘ T (v s) k ∘ α s,(hi s).comp (((continuous_fst.add ((((cv s).comp continuous_fst).comp continuous_snd).const_smul k)).prodMk continuous_snd).comp (hc s))⟩
  have mp (s:S) (k:ℤ) : MeasurePreserving (A s k) ξ ξ := by
    let t:=fun y:Y=>k • v s y.1
    have ht:Measurable t := (((cv s).comp continuous_fst).const_smul k).measurable
    have hy := (MeasurePreserving.id ν).skew_product (measurable_snd.add (ht.comp measurable_fst)) (Eventually.of_forall (fun x => (measurePreserving_add_right μ (t x)).map_eq))
    exact (him s).comp ((Measure.measurePreserving_swap.comp (hy.comp Measure.measurePreserving_swap)).comp (hp s))
  let F (s:S) (k:ℤ) := g s ∘ T (v s) k ∘ α s
  have orb (s:S) : ∃ h:∀ k, MemLp (F s k) 2 ξ, (∀ k,(∫x,F s k x ∂ξ)=0) ∧ Orthonormal ℂ (fun k=>(h k).toLp (F s k)) := by
    obtain ⟨I,inst,m,P,r,V,p,l,u,hr,hs,hd,h8,hl,hu,hv,hP,flat,eqv,eqg⟩:=s.down.property.2.2
    change g s = _ at eqg
    dsimp only [F]; rw [eqg]
    exact rawOrbit m P hr.1 hr.2.1 (fun i=>(hP i).1) (fun i=>(hP i).2.1) (v s) (cv s) flat (α s) (hc s) (hp s)
  let h (s:S) := (orb s).choose
  let f (s:S) := (h s 0).toLp (F s 0)
  let o (s:S) (k:ℤ) := Lp.compMeasurePreserving (A s k) (mp s k) (f s)
  have fa (s:S) : ⇑(f s) =ᵐ[ξ] g s ∘ α s := by
    filter_upwards [(h s 0).coeFn_toLp] with x hx
    change f s x = F s 0 x at hx
    simpa only [F,T,Function.comp_apply,zero_smul,add_zero] using hx
  have oa (s:S) (k:ℤ) : ⇑(o s k) =ᵐ[ξ] F s k := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (f s) (mp s k),(mp s k).quasiMeasurePreserving.ae (fa s)] with x hx hy
    simpa [o,A,F] using hx.trans hy
  have la (s:S) (c:ℤ→₀ℂ) : ⇑(c.sum fun k b=>b • o s k) =ᵐ[ξ] fun x=>∑ k∈c.support,c k*F s k x := by
    filter_upwards [Lp.coeFn_finsetSum c.support (fun k=>c k • o s k),ae_all_iff.mpr (oa s),ae_all_iff.mpr (fun k=>Lp.coeFn_smul (c k) (o s k))] with x hx hy hz
    change (∑ k∈c.support,c k • o s k) x = _
    rw [hx];simp only [Finset.sum_apply,Pi.smul_apply,hz,hy,smul_eq_mul]
  have rep {f g:X→ℂ} {a b:Lp ℂ 2 ξ} (ha:⇑a =ᵐ[ξ] f) (hb:⇑b =ᵐ[ξ] g) : D f g = dist a b := by
    have hf := (Lp.memLp a).ae_eq ha
    have hg := (Lp.memLp b).ae_eq hb
    rw [show D f g = _ from physicalDist_eq_norm hf hg,show hf.toLp f=a from Lp.ext (hf.coeFn_toLp.trans ha.symm),show hg.toLp g=b from Lp.ext (hg.coeFn_toLp.trans hb.symm),dist_eq_norm]
  refine assembleStates S A mp f d ?_ ?_ ?_ (finiteControl S A mp f)
  · intro s
    refine ⟨fun x=>?_,fun i j x=>?_,?_,?_⟩
    · simp [A,T]
    · simp [A,T,add_zsmul,add_comm,add_left_comm,add_assoc]
    · have he : o s = fun k=>(h s k).toLp (F s k) := funext fun k=>Lp.ext ((oa s k).trans (h s k).coeFn_toLp.symm)
      change Orthonormal ℂ (o s); rw [he]; exact (orb s).choose_spec.2
    · intro k
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans ((orb s).choose_spec.1 k)
      filter_upwards [(memLp_const (1:ℂ) : MemLp _ 2 ξ).coeFn_toLp,oa s k] with x hx hy
      change inner ℂ _ (o s k x) = _
      rw [hx,hy];simp
  · intro b hb
    obtain ⟨I,inst,m,P,r,V,p,d0,l,u,hr,hs,hd,h8,hb',hl,hlu,hu,hv,hP,flat⟩:=rawSeed b hb
    let z:C0 := (Equiv.refl X,(fun x=>(p.lift x:U)),w m P 1,d0)
    have hz : Valid z := ⟨I,inst,m,P,r,V,p,l,u,hr,hs,hd,h8,hl,hu,hv,hP,flat,rfl,rfl⟩
    exact ⟨ULift.up ⟨z,continuous_id,MeasurePreserving.id ξ,hz⟩,hb'⟩
  · intro a ar ac ab s N b e κ hb he hκ
    obtain ⟨I,inst,m,P,r,V,p,l,u,hr,hs,hd,h8,hl,hu,hv,hP,flat,eqv,eqg⟩:=s.down.property.2.2
    change v s = _ at eqv
    change g s = _ at eqg
    let a' : C(X,ℂ) := ⟨a ∘ (α s).symm,a.continuous.comp (hi s)⟩
    have ac' : (∫ x,a' x ∂ξ)=0 := ((him s).integral_comp ((hi s).measurableEmbedding (α s).symm.injective) a).trans ac
    obtain ⟨γ,hγ,huc⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous (hi s)) b hb
    change (∑ i,M (v s) (m i) (P i))=μ at flat
    rw [eqv] at flat
    have hsmall : d s < 1/2 := lt_trans h8 (by norm_num)
    obtain ⟨J,ins,j,B,t,W,q,d1,L,H,β,c,hr',hs',hd',h8',hκ',hl',hlu',hu',hv',hB,flat',hβ,hβm,hmap,hvec,htest⟩:=rawStep prep white m P r hr (d s) l u hd.le hsmall hl hu hP V p hs hv flat a' (fun x=>ar _) ac' (fun x=>ab _) N b e κ (γ/2) hb he hκ (half_pos hγ)
    let z:C0 := ((α s).trans β,(fun x=>(q.lift x:U)),w j B 1,d1)
    have hz : Valid z := ⟨J,ins,j,B,t,W,q,L,H,hr',hs',hd',h8',hl',hu',hv',hB,flat',rfl,rfl⟩
    let s' : S := ULift.up ⟨z,hβ.comp (hc s),hβm.comp (hp s),hz⟩
    refine ⟨s',c,hκ',?_,?_,?_⟩
    · rw [← rep (fa s) (fa s')]
      change D (g s ∘ α s) ((w j B 1 ∘ β) ∘ α s) < b
      rw [eqg]; exact (physicalDist_continuous_comp (α s) (hc s) (hp s) _ _).trans_lt hvec
    · intro k hk
      apply (ContinuousMap.dist_le hb.le).mpr
      intro x
      rw [dist_comm]
      have hh:=huc ((hmap k hk (α s x)).trans_lt (half_lt_self hγ))
      change dist ((α s).symm (β.symm (T (fun x=>(q.lift x:U)) k (β (α s x))))) ((α s).symm (T (v s) k (α s x))) ≤ b
      rw [eqv];exact hh.le
    · rw [← rep (ContinuousMap.coeFn_toLp ξ a) (la s' c)]
      have haa : (a:X→ℂ)=a' ∘ α s := by funext x; simp [a']
      change D a (((fun z=>∑ k∈c.support,c k*w j B 1 (T (fun x=>(q.lift x:U)) k z)) ∘ β) ∘ α s) < _
      rw [haa];exact (physicalDist_continuous_comp (α s) (hc s) (hp s) _ _).trans_lt htest

end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1
