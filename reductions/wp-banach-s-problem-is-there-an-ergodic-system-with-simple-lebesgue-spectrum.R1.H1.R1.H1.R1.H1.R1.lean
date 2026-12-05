import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1
import Mathlib
-- Adapted from OpenAI openai/math @3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0.
namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H1_R1
open MeasureTheory Set Function
open scoped ContDiff ComplexConjugate
def H1 : Prop :=
 let U:=UnitAddCircle
 let Y:=U×U
 let X:=U×Y
 let μ:=AddCircle.haarAddCircle
 let ν:=μ.prod μ
 let ξ:=μ.prod ν
 let D:=fun(f g:X→ℂ)=>Real.sqrt (∫x,‖f x-g x‖^2 ∂ξ)
 let T:=fun(v:U→U)(k:ℤ)(x:X)=>(x.1+k•v x.2.1,x.2)
 let w:=fun {I:Type}[Fintype I](m:I→ℤ)(A:I→Y→ℂ)(b:I→ℂ)(x:X)=>∑i,b i*(A i x.2*fourier (m i) x.1)
 let M:=fun(v:U→U)(k:ℤ)(A:Y→ℂ)=>Measure.map (fun y:Y=>k•v y.1) (ν.withDensity fun y=>ENNReal.ofReal (‖A y‖^2))
 let R:=fun {I:Type}(m:I→ℤ)(A:I→Y→ℂ)(s:I→I)=>(∀ i,m i≠0)∧Involutive s∧(∀ i,m (s i)= -m i)∧∀ i y,A (s i) y=conj (A i y)
 let P:=fun {I:Type}(A:I→Y→ℂ)(s:I→I)(G:I→U→ℝ→ℂ)(V:ℝ→ℝ)(d:ℝ)=>∃ l u r:ℝ,d<l∧l≤u∧u<1-d∧0<r∧(∀ x∈Icc (l-2*r) (u+2*r),0<deriv V x)∧∀ i,Continuous (A i)∧ContDiff ℝ ∞ (fun x:ℝ×ℝ=>A i (x.1,x.2))∧(∀ a (x:ℝ),x∈Ioc 0 1→A i (x,a)=G i a x)∧(∀ a,ContDiff ℝ 2 (G i a))∧Continuous (G i).uncurry∧Continuous (fun y:U×ℝ=>deriv (G i y.1) y.2)∧ContDiff ℝ ∞ (fun y:ℝ×ℝ=>G i y.2 y.1)∧(∀ a,support (G i a)⊆Ioc l u)∧∀ a x,G (s i) a x=conj (G i a x)
 let K:=fun(V:ℝ→ℝ)(q:Periodic V 1)(d:ℝ)(f:X→ℂ)(p:U→ℝ)c=>∃(I:Type)(_i:Fintype I)(m:I→ℤ)(A:I→Y→ℂ)(s:I→I)(G:I→U→ℝ→ℂ),R m A s∧P A s G V d∧f=w m A 1∧(c=true→Injective m∧Integrable p μ∧(∀ z,0≤p z)∧(∑i,M (fun z=>(q.lift z:U)) (m i) (A i))=μ.withDensity fun z=>ENNReal.ofReal (p z))
 ∀ {I:Type}[Fintype I](m:I→ℤ)(A:I→Y→ℂ)(s:I→I),Injective m→R m A s→∀ (d l u:ℝ),0≤d→d<1/2→d<l→u<1-d→
 (∀ i,Measurable (A i)∧MemLp (A i) 2 ν∧support (A i)⊆((fun t:ℝ=>(t:U)) '' Icc l u)×ˢuniv)→
 ∀(V:ℝ→ℝ)(p:Periodic V 1),ContDiff ℝ ∞ V→(∀ x∈Ioo d (1-d),0<deriv V x)→
 let v:=fun z=>(p.lift z:U)
 (∑i,M v (m i) (A i))=μ→∀ (h:C(X,ℂ)),(∀ x,conj (h x)=h x)→(∫x,h x ∂ξ)=0→(∀ x,‖h x‖≤1)→∀ (N:ℕ)(e:ℝ),0<e→
 ∃(W:ℝ→ℝ)(q:Periodic W 1)(a:ℝ)(α:Equiv.Perm X)(f g:X→ℂ)(b:U→ℝ),0<a∧a < min e (1/8)∧ContDiff ℝ ∞ W∧(∀ x∈Ioo a (1-a),0<deriv W x)∧K W q a f b true∧K W q a g 0 false∧Continuous α∧MeasurePreserving α ξ ξ∧(∀ k:ℤ,k.natAbs≤N→∀ z,dist (α.symm (T (fun x=>(q.lift x:U)) k (α z))) (T v k z)≤e)∧D (w m A 1) (f∘α)<e∧D h (g∘α)<Real.sqrt (2*d)+e∧(∫ z,|b z-1| ∂μ)<e

def H2 : Prop :=
 let U:=UnitAddCircle
 let Y:=U×U
 let X:=U×Y
 let μ:=AddCircle.haarAddCircle
 let ν:=μ.prod μ
 let ξ:=μ.prod ν
 let D:=fun(f g:X→ℂ)=>Real.sqrt (∫x,‖f x-g x‖^2 ∂ξ)
 let T:=fun(v:U→U)(k:ℤ)(x:X)=>(x.1+k•v x.2.1,x.2)
 let w:=fun {I:Type}[Fintype I](m:I→ℤ)(A:I→Y→ℂ)(b:I→ℂ)(x:X)=>∑i,b i*(A i x.2*fourier (m i) x.1)
 let M:=fun(v:U→U)(k:ℤ)(A:Y→ℂ)=>Measure.map (fun y:Y=>k•v y.1) (ν.withDensity fun y=>ENNReal.ofReal (‖A y‖^2))
 let R:=fun {I:Type}(m:I→ℤ)(A:I→Y→ℂ)(s:I→I)=>(∀ i,m i≠0)∧Involutive s∧(∀ i,m (s i)= -m i)∧∀ i y,A (s i) y=conj (A i y)
 let P:=fun {I:Type}(A:I→Y→ℂ)(s:I→I)(G:I→U→ℝ→ℂ)(V:ℝ→ℝ)(d:ℝ)=>∃ l u r:ℝ,d<l∧l≤u∧u<1-d∧0<r∧(∀ x∈Icc (l-2*r) (u+2*r),0<deriv V x)∧∀ i,Continuous (A i)∧ContDiff ℝ ∞ (fun x:ℝ×ℝ=>A i (x.1,x.2))∧(∀ a (x:ℝ),x∈Ioc 0 1→A i (x,a)=G i a x)∧(∀ a,ContDiff ℝ 2 (G i a))∧Continuous (G i).uncurry∧Continuous (fun y:U×ℝ=>deriv (G i y.1) y.2)∧ContDiff ℝ ∞ (fun y:ℝ×ℝ=>G i y.2 y.1)∧(∀ a,support (G i a)⊆Ioc l u)∧∀ a x,G (s i) a x=conj (G i a x)
 let K:=fun(V:ℝ→ℝ)(q:Periodic V 1)(d:ℝ)(f:X→ℂ)(p:U→ℝ)c=>∃(I:Type)(_i:Fintype I)(m:I→ℤ)(A:I→Y→ℂ)(s:I→I)(G:I→U→ℝ→ℂ),R m A s∧P A s G V d∧f=w m A 1∧(c=true→Injective m∧Integrable p μ∧(∀ z,0≤p z)∧(∑i,M (fun z=>(q.lift z:U)) (m i) (A i))=μ.withDensity fun z=>ENNReal.ofReal (p z))
 ∀(V:ℝ→ℝ)(p:Periodic V 1)(d:ℝ)(f g:X→ℂ)(b:U→ℝ),0≤d→d<1/2→ ContDiff ℝ ∞ V→(∀ x∈Ioo d (1-d),0<deriv V x)→K V p d f b true→K V p d g 0 false→∀(N:ℕ)(e:ℝ),0<e→
 ∃(J:Type)(_i:Fintype J)(j:J→ℤ)(B:J→Y→ℂ)(G:J→U→ℝ→ℂ)(s:J→J)(c:J→ℂ)(W:ℝ→ℝ)(q:Periodic W 1)(a:ℝ)(α:Equiv.Perm X),
 let v:=fun z=>(q.lift z:U)
 0<a∧a < min e (1/8)∧ContDiff ℝ ∞ W∧(∀ x∈Ioo a (1-a),0<deriv W x)∧Injective j∧R j B s∧P B s G W a∧(∀ i,c (s i)=conj (c i))∧(∀ i x y,‖B i (x,y)‖=‖B i (x,0)‖)∧(∀ i y x,‖G i y x‖=‖G i 0 x‖)∧Continuous α∧MeasurePreserving α ξ ξ∧(∀ k:ℤ,k.natAbs≤N→∀ z,dist (α.symm (T v k (α z))) (T (fun x=>(p.lift x:U)) k z)≤e)∧D f (w j B 1∘α)<e∧D g (w j B c∘α)<e∧∃ h:J→C(U,ℝ),(∀ i,(∀ z,0≤h i z)∧M v (j i) (B i)=μ.withDensity fun z=>ENNReal.ofReal (h i z))∧(∫z,|(∑i,h i z)-b z| ∂μ)<e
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
theorem main : H1 → H2 → OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1.H1 := by
 intro one two
 classical
 dsimp only [OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1.H1]
 intro I fi m A s ⟨inj,nz,iv,idx,amp⟩ d l u hd hd' hl hu hA V p hs hv hf h hr hc hb N ε hε
 obtain ⟨W,q,a,α,f,g,b,ha,ha',ws,hw,Kf,Kg,hα,hμ,hk,h₁,h₂,h₃⟩ := one m A s inj ⟨nz,iv,idx,amp⟩ d l u hd hd' hl hu hA V p hs hv hf h hr hc hb N (ε/2) (half_pos hε)
 have uc := CompactSpace.uniformContinuous_of_continuous hα.homeoOfEquivCompactToT2.symm.continuous
 obtain ⟨γ,hγ,huc⟩ := Metric.uniformContinuous_iff.mp uc (ε/2) (half_pos hε)
 let e:=min (γ/2) (ε/2)
 have he : 0<e := lt_min (half_pos hγ) (half_pos hε)
 have heε : e≤ε/2 := min_le_right _ _
 have heγ : e<γ := (min_le_left _ _).trans_lt (half_lt_self hγ)
 obtain ⟨J,inst,j,B,G,t,c,U,q',a',β,ha0,ha8,us,hu',ij,rj,⟨L,H,r,hL,hH,hU,hr',hw',hB⟩,hbc,sp,sp',hβ,hμ',hk',h₁',h₂',z,hz,h₃'⟩ := two W q a f g b ha.le (by have := (lt_min_iff.mp ha').2;linarith) ws hw Kf Kg N e he
 letI : Fintype J := inst
 refine ⟨J,inst,j,B,G,t,c,L,H,a',r,U,q',α.trans β,⟨ij,rj⟩,hbc,ha0,lt_min ((lt_min_iff.mp ha8).1.trans_le (heε.trans (half_le_self hε.le))) (lt_min_iff.mp ha8).2,hL,hH,hU,hr',us,hu',hw',fun i=>?_,hβ.comp hα,hμ'.comp hμ,?_,?_,?_,z,hz,?_⟩
 · rcases hB i with ⟨v,w,x,y,u,t,n,l,h⟩;exact ⟨v,w,sp i,x,y,u,t,n,l,sp' i,h⟩
 · intro k hN x
   have h₁ := hk k hN x
   have h₂ := huc ((hk' k hN (α x)).trans_lt heγ)
   apply (dist_triangle _ _ _).trans
   exact (add_le_add h₂.le h₁).trans (by linarith)
 · obtain ⟨I',fi',m',A',s',G',_,⟨_,_,_,_,_,_,_,_,con⟩,ef,_⟩ := Kf
   have cf : Continuous f := by rw [ef];exact continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_packet (con i).1))
   let w := fun x:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))=>∑ i,(1:I→ℂ) i*(A i x.2*fourier (m i) x.1)
   let w' := fun x:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))=>∑ i,(1:J→ℂ) i*(B i x.2*fourier (j i) x.1)
   have cw' : Continuous w' := continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_packet (hB i).1))
   have mw : MemLp w 2 (AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) := by
     have hx : w=(fun {I:Type} [Fintype I] (m:I→ℤ)(A:I→(UnitAddCircle × UnitAddCircle)→ℂ)(x:(UnitAddCircle × (UnitAddCircle × UnitAddCircle)))=>∑i,(fun (m:ℤ)(A:(UnitAddCircle × UnitAddCircle)→ℂ)(x:(UnitAddCircle × (UnitAddCircle × UnitAddCircle)))=>A x.2*fourier m x.1) (m i) (A i) x) m A := by funext x; simp [w]
     rw [hx]; exact memLp_finitePacketVector (fun i=>(hA i).2.1)
   change (fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) w (w' ∘ (α.trans β)) < ε
   change (fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) w (f ∘ α)<ε/2 at h₁
   change (fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) f (w' ∘ β)<e at h₁'
   have tri := physicalDist_triangle mw (continuous_triple_memLp (cf.comp hα)) (continuous_triple_memLp (cw'.comp (hβ.comp hα)))
   change (fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) w (w' ∘ (α.trans β)) ≤ _+(fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) (f ∘ α) ((w' ∘ β) ∘ α) at tri
   rw [physicalDist_continuous_comp α hα hμ] at tri
   linarith
 · obtain ⟨I',fi',m',A',s',G',_,⟨_,_,_,_,_,_,_,_,con⟩,eg,_⟩ := Kg
   have cg : Continuous g := by rw [eg];exact continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_packet (con i).1))
   let w' := fun x:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))=>∑ i,c i*(B i x.2*fourier (j i) x.1)
   have cw' : Continuous w' := continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_packet (hB i).1))
   change (fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) h (w' ∘ (α.trans β)) < _
   change (fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) h (g ∘ α)<_ at h₂
   change (fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) g (w' ∘ β)<e at h₂'
   have tri := physicalDist_triangle (continuous_triple_memLp h.continuous) (continuous_triple_memLp (cg.comp hα)) (continuous_triple_memLp (cw'.comp (hβ.comp hα)))
   change (fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) h (w' ∘ (α.trans β)) ≤ _+(fun(f g:(UnitAddCircle × (UnitAddCircle × UnitAddCircle))→ℂ)=>Real.sqrt (∫ x, ‖f x-g x‖^2 ∂(AddCircle.haarAddCircle.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))) (g ∘ α) ((w' ∘ β) ∘ α) at tri
   rw [physicalDist_continuous_comp α hα hμ] at tri
   linarith
 · obtain ⟨_,_,_,_,_,_,_,_,_,hbs⟩ := Kf
   have hi : Integrable (fun x=>∑i,z i x) AddCircle.haarAddCircle := integrable_finsetSum _ (fun i _=>(z i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
   have tri:=densityDist_triangle hi (hbs rfl).2.1 (integrable_const (1:ℝ))
   exact (tri.trans_lt (add_lt_add h₃' h₃)).trans_le (by linarith)
end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H1_R1
