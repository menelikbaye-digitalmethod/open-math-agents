import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
-- Adapted from OpenAI openai/math @3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0).
namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
open MeasureTheory Set Function Filter
open scoped ContDiff Topology ComplexConjugate FourierTransform
noncomputable section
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
 ∀ b:Z, Involutive τ → (∀ i,‖b i‖ ≤ 1) → (∀ i,b (τ i)=conj (b i)) →
 ∀ (v:F) p V o l u (h:Periodic V 1), S v p V o l u → m p<2 → ∀ (k N:ℕ)(A:U→ℂ)(s d:ℝ), Continuous A → 0<s → 0<d → d≤1/100 →
 let E:=λ(p:P)(A:U→ℂ)(k:ℕ)=>∫z,∑i,p i z*‖A z-(k:ℂ)*b i‖^2 ∂μ
 ∃ f q W,∃(g:Periodic W 1)(l u:ℝ)(β:G),∃ B r,S f q W 0 l u∧Continuous B∧E q B (k+1)≤E p A k+5/d∧H p-301*d^2≤H q∧m q< min 2 (m p+s)∧0<r∧r< min s (1/8)∧r<l∧u<1-r∧(∀ x∈Ioo r (1-r),0<deriv W x)∧Continuous β∧MeasurePreserving β ν ν∧(∀ i,Continuous (v i) ∧ Continuous (f i) ∧ Real.sqrt (∫x,‖v i x-f i (β x)‖^2 ∂ν)<s)∧∀ k:ℤ,k.natAbs≤N→∀ x,dist (M g β k x) (M h (Equiv.refl T) k x)<s

def H2 : Prop := let U:=UnitAddCircle;let T:=U×U×U;let μ:=AddCircle.haarAddCircle (T:=(1:ℝ));let ν:=μ.prod (μ.prod μ)
 let D:=fun(f g:T→ℂ)=>Real.sqrt (∫x,‖f x-g x‖^2 ∂ν)
 ∀(n:ℕ)(f g:Fin n→T→ℂ)(b:Fin n→ℂ)(r:ℝ),(∀ i,Continuous (f i))→(∀ i,Continuous (g i))→(∀ i,D (f i) (g i)≤r)→D (fun x=>∑i,b i*f i x) (fun x=>∑i,b i*g i x)≤(∑i,‖b i‖)*r
lemma norm_toLp_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 ν) : ‖hf.toLp f‖^2=∫ x, ‖f x‖^2 ∂ν := by
  calc
    _ = inner ℝ (hf.toLp f) (hf.toLp f) := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, inner ℝ (hf.toLp f x) (hf.toLp f x) ∂ν := L2.inner_def _ _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx,real_inner_self_eq_norm_sq]
lemma physicalError_eq_norm {f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ}
    (hf : MemLp f 2 ((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) (hg : MemLp g 2 ((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) :
    (fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => ∫ x, ‖f x-g x‖^2 ∂((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) f g=‖hf.toLp f-hg.toLp g‖^2 := by
  rw [← hf.toLp_sub hg,norm_toLp_sq]
  rfl
lemma physicalDist_eq_norm {f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ}
    (hf : MemLp f 2 ((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) (hg : MemLp g 2 ((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) :
    (fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => Real.sqrt ((fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => ∫ x, ‖f x-g x‖^2 ∂((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) f g)) f g=‖hf.toLp f-hg.toLp g‖ := by
  exact (congrArg Real.sqrt (physicalError_eq_norm hf hg)).trans (Real.sqrt_sq (norm_nonneg _))
lemma physicalDist_triangle {f g h : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ}
    (hf : MemLp f 2 ((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) (hg : MemLp g 2 ((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) (hh : MemLp h 2 ((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) :
    (fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => Real.sqrt ((fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => ∫ x, ‖f x-g x‖^2 ∂((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) f g)) f h ≤ (fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => Real.sqrt ((fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => ∫ x, ‖f x-g x‖^2 ∂((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) f g)) f g+(fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => Real.sqrt ((fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => ∫ x, ‖f x-g x‖^2 ∂((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) f g)) g h := by
  rw [physicalDist_eq_norm hf hh,physicalDist_eq_norm hf hg,physicalDist_eq_norm hg hh]
  simpa only [dist_eq_norm] using dist_triangle (hf.toLp f) (hg.toLp g) (hh.toLp h)
lemma physicalDist_continuous_comp (α : Equiv.Perm (UnitAddCircle×UnitAddCircle×UnitAddCircle)) (hc : Continuous α)
    (hm : MeasurePreserving α ((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) ((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) :
    (fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => Real.sqrt ((fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => ∫ x, ‖f x-g x‖^2 ∂((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) f g)) (f ∘ α) (g ∘ α)=(fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => Real.sqrt ((fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => ∫ x, ‖f x-g x‖^2 ∂((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) f g)) f g := by
  exact congrArg Real.sqrt (hm.integral_comp (hc.measurableEmbedding α.injective) (fun x => ‖f x-g x‖^2))
lemma continuous_triple_memLp {f : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ} (hf : Continuous f) : MemLp f 2 ((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma scalePrev {n} (a : Fin n → UnitAddCircle → ℝ) (b : Fin n → ℂ) (A : UnitAddCircle → ℂ) (k : ℕ) {M : ℝ} (hm : 0<M) :
 (fun {n : ℕ} (p:Fin n→UnitAddCircle→ℝ) (b:Fin n→ℂ) (A:UnitAddCircle→ℂ) (k:ℕ) => ∫z, ∑ i,p i z*‖A z-(k:ℂ)*b i‖^2 ∂(AddCircle.haarAddCircle (T:=(1:ℝ)))) a (fun i=>(M:ℂ)*b i) (fun z=>(M:ℂ)*A z) k=M^2*(fun {n : ℕ} (p:Fin n→UnitAddCircle→ℝ) (b:Fin n→ℂ) (A:UnitAddCircle→ℂ) (k:ℕ) => ∫z, ∑ i,p i z*‖A z-(k:ℂ)*b i‖^2 ∂(AddCircle.haarAddCircle (T:=(1:ℝ)))) a b A k := by
 rw [← integral_const_mul]
 apply integral_congr_ae
 filter_upwards with z
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw [show (M:ℂ)*A z-(k:ℂ)*((M:ℂ)*b i)=(M:ℂ)*(A z-(k:ℂ)*b i) by ring,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm];ring
lemma D_eq {n} (v w : Fin n → (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) (b : Fin n → ℂ) :
 Real.sqrt (∫ x, ‖∑ i,b i*(v i x-w i x)‖^2 ∂((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)))=(fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => Real.sqrt ((fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => ∫ x, ‖f x-g x‖^2 ∂((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) f g)) (fun x=>∑ i,b i*v i x) (fun x=>∑ i,b i*w i x) := by
 simp only [mul_sub,Finset.sum_sub_distrib]
theorem main : H1 → H2 → OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
 intro H weight
 classical
 dsimp only [OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1]
 intro n τ b hτ hrb
 let M : ℝ := 1 + ∑ r, ‖b r‖
 have hM : 0 < M := by dsimp [M]; positivity
 let tags := fun i => b i/(M:ℂ)
 have hb i : ‖tags i‖ ≤ 1 := by
   simp only [tags,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]
   apply (div_le_one hM).2
   dsimp [M]; linarith [Finset.single_le_sum (fun s _ => norm_nonneg (b s)) (Finset.mem_univ i)]
 have hr i : tags (τ i)=conj (tags i) := by simp only [tags,hrb,map_div₀,Complex.conj_ofReal]
 refine ⟨301+5*M^2,by positivity,?_⟩
 intro α v₀ v p V o l u h hα pα hv₀ hS hm k N A s d hA hs hd hd1
 have hsym:Continuous α.symm := (α.toHomeomorphOfContinuousClosed hα hα.isClosedMap).continuous_symm
 obtain ⟨ζ,hζ,huc⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hsym) s hs
 let t:=s/((n:ℝ)+M+1)
 have ht:0<t:=div_pos hs (by positivity)
 let tol:=min s (min t ζ)
 have hp:0<tol:=lt_min hs (lt_min ht hζ)
 let A' := fun z=>A z/(M:ℂ)
 have hA':Continuous A':=hA.div_const _
 obtain ⟨f,q,W,g,l',u',β,B,r,hf,hB,he,hH,hq,hr0,hrs,hrl,hur,hder,hβ,pβ,hcoord,hclose⟩ := H n τ tags hτ hb hr v p V o l u h hS hm k N A' tol d hA' hp hd hd1
 have hscale : (fun i=>(M:ℂ)*tags i)=b := by funext i; dsimp [tags]; field_simp [show (M:ℂ)≠0 by exact_mod_cast hM.ne']
 have hscaleA : (fun z=>(M:ℂ)*A' z)=A := by funext z; dsimp [A']; field_simp [show (M:ℂ)≠0 by exact_mod_cast hM.ne']
 have hdist (b' : Fin n → ℂ) (hb' : (∑ i, ‖b' i‖) ≤ (n:ℝ)+M) : (fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => Real.sqrt ((fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => ∫ x, ‖f x-g x‖^2 ∂((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) f g)) (fun x=>∑ i,b' i*v i x) (fun x=>∑ i,b' i*f i (β x)) < s := by
   have hh:=weight n v (fun i=>f i ∘ β) b' t (fun i=>(hcoord i).1) (fun i=>(hcoord i).2.1.comp hβ) (fun i=>((hcoord i).2.2.le.trans ((min_le_right ..).trans (min_le_left ..)) : (fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => Real.sqrt ((fun (f g : (UnitAddCircle×UnitAddCircle×UnitAddCircle) → ℂ) => ∫ x, ‖f x-g x‖^2 ∂((AddCircle.haarAddCircle (T:=(1:ℝ))).prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))) f g)) (v i) (f i ∘ β) ≤ t))
   refine hh.trans_lt ?_
   dsimp only [t];rw [←mul_div_assoc,div_lt_iff₀ (by positivity : 0<(n:ℝ)+M+1)]
   nlinarith [mul_le_mul_of_nonneg_right hb' hs.le]
 have hb1 : (∑ i:Fin n,‖(1:Fin n→ℂ) i‖) ≤ (n:ℝ)+M := by simp [hM.le]
 refine ⟨f,q,W,g,l',u',α.trans β,fun z=>(M:ℂ)*B z,r,hf,continuous_const.mul hB,?_,?_,?_,hr0,?_,hrl,hur,hder,hβ.comp hα,pβ.comp pα,?_,?_⟩
 · change (fun {n : ℕ} (p:Fin n→UnitAddCircle→ℝ) (b:Fin n→ℂ) (A:UnitAddCircle→ℂ) (k:ℕ) => ∫z, ∑ i,p i z*‖A z-(k:ℂ)*b i‖^2 ∂(AddCircle.haarAddCircle (T:=(1:ℝ)))) q b _ (k+1) ≤ (fun {n : ℕ} (p:Fin n→UnitAddCircle→ℝ) (b:Fin n→ℂ) (A:UnitAddCircle→ℂ) (k:ℕ) => ∫z, ∑ i,p i z*‖A z-(k:ℂ)*b i‖^2 ∂(AddCircle.haarAddCircle (T:=(1:ℝ)))) p b A k+_
   rw [←hscale,scalePrev _ _ _ _ hM,←hscaleA,scalePrev _ _ _ _ hM]
   have hh:=mul_le_mul_of_nonneg_left he (sq_nonneg M)
   change M^2*(fun {n : ℕ} (p:Fin n→UnitAddCircle→ℝ) (b:Fin n→ℂ) (A:UnitAddCircle→ℂ) (k:ℕ) => ∫z, ∑ i,p i z*‖A z-(k:ℂ)*b i‖^2 ∂(AddCircle.haarAddCircle (T:=(1:ℝ)))) q tags B _ ≤ M^2*((fun {n : ℕ} (p:Fin n→UnitAddCircle→ℝ) (b:Fin n→ℂ) (A:UnitAddCircle→ℂ) (k:ℕ) => ∫z, ∑ i,p i z*‖A z-(k:ℂ)*b i‖^2 ∂(AddCircle.haarAddCircle (T:=(1:ℝ)))) p tags A' k+5/d) at hh
   apply hh.trans
   rw [mul_add,add_le_add_iff_left,←mul_div_assoc]; apply div_le_div_of_nonneg_right _ hd.le; linarith
 · apply le_trans _ hH; nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg d)]
 · exact hq.trans_le (min_le_min_left _ (add_le_add_right (min_le_left ..) _))
 · exact hrs.trans_le (min_le_min_right _ (min_le_left ..))
 · intro b' hb'
   have hb'' : (∑ i, ‖b' i‖) ≤ (n:ℝ)+M := by
     rcases hb' with hb'|hb'
     · subst b'; exact hb1
     · have eq:b'=b:=hb'; subst b'; dsimp [M]; linarith [Nat.cast_nonneg (α:=ℝ) n]
   change Real.sqrt _ < Real.sqrt _ + s
   rw [D_eq,D_eq]
   let f₀:=fun x=>∑ i,b' i*v₀ i x
   let g:=fun x=>∑ i,b' i*v i x
   let j:=fun x=>∑ i,b' i*f i (β x)
   have htri:=physicalDist_triangle (continuous_triple_memLp (f:=f₀) (continuous_finsetSum _ fun i _=>continuous_const.mul (hv₀ i))) (continuous_triple_memLp (f:=g ∘ α) ((continuous_finsetSum _ fun i _=>continuous_const.mul ((hcoord i).1)).comp hα)) (continuous_triple_memLp (f:=j ∘ α) ((continuous_finsetSum _ fun i _=>continuous_const.mul (((hcoord i).2.1).comp hβ)).comp hα))
   rw [physicalDist_continuous_comp α hα pα] at htri
   exact htri.trans_lt (add_lt_add_right (hdist b' hb'') _)
 · intro j hj x
   apply huc
   exact (hclose j hj (α x)).trans_le ((min_le_right ..).trans (min_le_right ..))

end
end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
