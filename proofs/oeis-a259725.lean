import OMAStatements.S_oeis_a259725

-- Problem: oeis-a259725
-- Credit: @bdolan02
/-!
# Natural densities for the nested floors of square roots of two and three

Clark Kimberling introduced the three sequences. The registered Lean statement is by
max-otc. The fractional parts of k√2, k√3 and k√6 describe the comparison on a torus.
Rational independence gives equidistribution. Slicing the discontinuity sets in the
shared coordinate proves that each boundary has Haar measure zero. Each of the three
signs contains an open box. Inverting these positive densities gives the enumerator
limits with the stated one-based indexing.

The finite-torus equidistribution argument uses the proof in bdolan02's A119242
submission. Its empirical measure calculation follows Air-crypto's MathOverflow
233214 formalization and its Fourier density uses David Loeffler's Mathlib work.

* Clark Kimberling, OEIS A259725, https://oeis.org/A259725
* H. Weyl, Über die Gleichverteilung von Zahlen mod. Eins, 1916,
  https://doi.org/10.1007/BF01475864
* A119242 proof, https://github.com/lefttosolve2/open-math-agents/pull/87756
* Air-crypto's preceding formalization,
  https://github.com/lefttosolve2/open-math-agents/commit/12c591b2b73cb09aeb708b2c68e77bbe068a2930
-/


noncomputable section
namespace NestedFloor
open Real Filter Set OMA.S_oeis_a259725
open scoped Topology

def cellValue (x y z : ℝ) : ℤ := ⌊z-√3*x⌋ - ⌊z-√2*y⌋

lemma floor_coordinate (a b t : ℝ) :
    ⌊b*(⌊a*t⌋ : ℝ)⌋ = ⌊a*b*t⌋ + ⌊Int.fract (a*b*t)-b*Int.fract (a*t)⌋ := by
  rw [← Int.floor_intCast_add]
  congr 1
  simp only [Int.fract]
  ring

lemma registered_coordinates (k : ℕ) :
    f k = cellValue (Int.fract (√2*k)) (Int.fract (√3*k)) (Int.fract ((√2*√3)*k)) := by
  unfold f cellValue
  rw [floor_coordinate (√2) (√3),floor_coordinate (√3) (√2)]
  rw [mul_comm (√3:ℝ) (√2)]
  omega

def smallBox (x : ℝ) := x ∈ Ioo 0 (1/16)
def largeBox (x : ℝ) := x ∈ Ioo (3/4) (7/8)
def middleBox (z : ℝ) := z ∈ Ioo (1/4) (1/2)

lemma box_signs {x y z : ℝ} (hz : middleBox z) :
    (smallBox x → largeBox y → 0 < cellValue x y z) ∧
    (smallBox x → smallBox y → cellValue x y z=0) ∧
    (largeBox x → smallBox y → cellValue x y z<0) := by
  have small {h a : ℝ} (ha : 0<a) (ha' : a<2) (hh : smallBox h) : ⌊z-a*h⌋ = 0 := by
    apply Int.floor_eq_zero_iff.mpr
    have lb := mul_pos ha hh.1
    have ub := mul_lt_mul_of_pos_right ha' hh.1
    exact ⟨by linarith [hz.1,hh.2],by linarith [hz.2]⟩
  have large {h a : ℝ} (ha : 1<a) (hh : largeBox h) : ⌊z-a*h⌋ < 0 := by
    have m := mul_lt_mul_of_pos_right ha (show 0<h by linarith [hh.1])
    have res : z-a*h<0 := by linarith [hh.1,hz.2]
    exact Int.floor_lt.mpr (by simpa using res)
  have s2 : 0 < (√2:ℝ) := by positivity
  have s3 : 0 < (√3:ℝ) := by positivity
  have eq2 : (√2:ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  have eq3 : (√3:ℝ)^2=3 := Real.sq_sqrt (by norm_num)
  have l2 : 1 < (√2:ℝ) := by nlinarith
  have l3 : 1 < (√3:ℝ) := by nlinarith
  have u2 : (√2:ℝ) < 2 := by nlinarith
  have u3 : (√3:ℝ) < 2 := by nlinarith
  unfold cellValue
  refine ⟨fun hx hy => ?_,fun hx hy => ?_,fun hx hy => ?_⟩
  · rw [small s3 u3 hx]; linarith [large l2 hy]
  · rw [small s3 u3 hx,small s2 u2 hy,sub_self]
  · rw [small s2 u2 hy,sub_zero]; exact large l3 hx

lemma density_enumerator (p : ℕ → Prop) [DecidablePred p] {d : ℝ} (hd : 0<d)
    (freq : Tendsto (fun n : ℕ => (Nat.count p n:ℝ)/n) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (Nat.nth p (n-1):ℝ)/n) atTop (𝓝 d⁻¹) := by
  have hi : (Set.ofPred p).Infinite := by
    by_contra h
    have hf : (Set.ofPred p).Finite := not_not.mp h
    have h0 : Tendsto (fun n : ℕ => (Nat.count p n:ℝ)/n) atTop (𝓝 0) :=
      squeeze_zero (fun n => by positivity)
        (fun n => div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hf n) (by positivity))
        (tendsto_const_div_atTop_nhds_zero_nat (hf.toFinset.card : ℝ))
    exact hd.ne' (tendsto_nhds_unique freq h0)
  have shifted : Tendsto (fun n : ℕ => ((Nat.count p n:ℝ)+1)/n) atTop (𝓝 d) := by
    simpa only [Pi.add_apply,add_div,add_zero] using freq.add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have up : Tendsto (fun n : ℕ => Nat.nth p (n-1)) atTop atTop :=
    (Nat.nth_strictMono hi).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  apply ((shifted.comp up).inv₀ hd.ne').congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simp only [Function.comp_apply,Pi.inv_apply,inv_div,Nat.count_nth_of_infinite hi]
  rw [Nat.cast_sub hn]; norm_num

theorem main_of_densities {pg pe pl : ℝ} (hg : 0<pg) (he : 0<pe) (hl : 0<pl)
    (hs : pg+pe+pl=1)
    (gLim : Tendsto (fun n : ℕ => (Nat.count (fun k => 0<k ∧ 0<f k) n:ℝ)/n) atTop (𝓝 pg))
    (eLim : Tendsto (fun n : ℕ => (Nat.count (fun k => 0<k ∧ f k=0) n:ℝ)/n) atTop (𝓝 pe))
    (lLim : Tendsto (fun n : ℕ => (Nat.count (fun k => 0<k ∧ f k<0) n:ℝ)/n) atTop (𝓝 pl)) :
    ∃ g e el : ℝ, Tendsto (fun n : ℕ => (G n:ℝ)/n) atTop (𝓝 g) ∧
      Tendsto (fun n : ℕ => (E n:ℝ)/n) atTop (𝓝 e) ∧
      Tendsto (fun n : ℕ => (L n:ℝ)/n) atTop (𝓝 el) ∧ 1/g+1/e+1/el=1 := by
  exact ⟨pg⁻¹,pe⁻¹,pl⁻¹,density_enumerator _ hg gLim,density_enumerator _ he eLim,
    density_enumerator _ hl lLim,by simpa using hs⟩

end NestedFloor
end


noncomputable section
namespace NestedFloor
open Real Filter Set Finset
open scoped Topology

private lemma irr3 : Irrational (√3:ℝ) := by
  simpa using (show Nat.Prime 3 by decide).irrational_sqrt
private lemma irr6 : Irrational (√6:ℝ) := by
  have ns : ¬ IsSquare (6 : ℕ) := by
    rintro ⟨n, hn⟩
    by_cases h : n ≤ 2
    · have bound := Nat.mul_le_mul h h
      omega
    · have low : 3 ≤ n := by omega
      have bound := Nat.mul_le_mul low low
      omega
  exact_mod_cast (irrational_sqrt_natCast_iff (n := 6)).mpr ns

private lemma independent_two {a b : ℚ} (h : (a:ℝ)+b*√2=0) : a=0 ∧ b=0 := by
  by_cases hb : b=0
  · simp [hb] at h
    exact ⟨by exact_mod_cast h,hb⟩
  · exfalso
    apply irrational_sqrt_two
    refine ⟨-a/b,?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast hb : (b:ℝ)≠0)).mpr
    linarith

private lemma sqrt_three_outside (u v : ℚ) : (√3 : ℝ) ≠ (u:ℝ)+v*√2 := by
  intro h
  have sq2 : (√2:ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  have sq3 : (√3:ℝ)^2=3 := Real.sq_sqrt (by norm_num)
  have p : (((u^2+2*v^2-3:ℚ):ℝ)) + ((2*u*v:ℚ):ℝ)*√2 = 0 := by
    push_cast
    have hh := congrArg (fun t : ℝ => t^2) h
    change (√3 : ℝ)^2 = ((u : ℝ) + v*√2)^2 at hh
    nlinarith only [hh,sq3,congrArg (fun t : ℝ => (v:ℝ)^2*t) sq2]
  obtain ⟨_,c⟩ := independent_two p
  rcases mul_eq_zero.mp c with k | hv
  · have hu : u=0 := (mul_eq_zero.mp k).resolve_left (by norm_num)
    rw [hu,Rat.cast_zero,zero_add] at h
    apply irr6
    refine ⟨2*v,?_⟩
    push_cast
    have root : (√6:ℝ) = √3*√2 := by
      rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤3)];norm_num
    rw [root,h,mul_assoc,←sq,sq2] <;> ring
  · apply irr3
    refine ⟨u,?_⟩
    simpa [hv] using h.symm

lemma biquadratic_independent {a b c d : ℚ}
    (h : (a:ℝ)+b*√2+((c:ℝ)+d*√2)*√3=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have sq2 : (√2:ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  have product : ((c:ℝ)+d*√2)*((c:ℝ)-d*√2) = (c:ℝ)^2-2*(d:ℝ)^2 := by
    ring_nf <;> rw [sq2] <;> ring
  by_cases den : c^2-2*d^2=0
  · have z : ((c:ℝ)+d*√2)*((c:ℝ)-d*√2)=0 := by rw [product];exact_mod_cast den
    have cd : c=0 ∧ d=0 := by
      rcases mul_eq_zero.mp z with hplus|hminus
      · exact independent_two hplus
      · have e : (c:ℝ)+((-d:ℚ):ℝ)*√2=0 := by push_cast;linarith
        simpa using independent_two e
    obtain ⟨ab,bb⟩ := independent_two (by simpa [cd.1,cd.2] using h : (a:ℝ)+b*√2=0)
    exact ⟨ab,bb,cd⟩
  · have norm : (√3:ℝ)*((c:ℝ)^2-2*(d:ℝ)^2) =
        (-(a:ℝ)*c+2*b*d)+((a:ℝ)*d-b*c)*√2 := by
      rw [←product,←mul_assoc,show √3*((c:ℝ)+d*√2)= -(a:ℝ)-b*√2 by linear_combination h]
      ring_nf <;> rw [sq2] <;> ring
    exfalso
    apply sqrt_three_outside ((-a*c+2*b*d)/(c^2-2*d^2)) ((a*d-b*c)/(c^2-2*d^2))
    push_cast
    have den' : (c:ℝ)^2-2*(d:ℝ)^2 ≠ 0 := by exact_mod_cast den
    rw [div_mul_eq_mul_div,←add_div,eq_div_iff den']
    exact norm

lemma no_integral_mode {a b c m : ℤ} (hne : a≠0 ∨ b≠0 ∨ c≠0) :
    (a:ℝ)*√2+(b:ℝ)*√3+c*(√2*√3) ≠ m := by
  intro he
  have rel : ((-(m:ℚ):ℚ):ℝ)+((a:ℚ):ℝ)*√2+(((b:ℚ):ℝ)+((c:ℚ):ℝ)*√2)*√3=0 := by
    push_cast;linear_combination he
  obtain ⟨_,ha,hb,hc⟩ := biquadratic_independent rel
  norm_cast at ha hb hc
  exact hne.elim (· ha) (fun h => h.elim (· hb) (· hc))

end NestedFloor
end


/-! The empirical Dirac measure calculation follows Air-crypto's one-dimensional
argument in the checked solution of MathOverflow 233214. The finite-product Kronecker proof is adapted from bdolan02's public A119242 proof, PR 87756. The Fourier density
on finite products is David Loeffler's Mathlib formalization. -/

namespace NestedFloorTorus
open Finset Set Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by rw [AddCircle.measure_univ]; simp⟩

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

private def empirical (x : ℕ → X) (N : ℕ) : Measure X :=
  ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ range (N+1), Measure.dirac (x k)

private instance (x : ℕ → X) (N : ℕ) : IsProbabilityMeasure (empirical x N) := by
  constructor
  rw [empirical, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, sum_const, card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)

private lemma emp_integral (x : ℕ → X) (N : ℕ) (f : X → ℂ) :
    ∫ t, f t ∂(empirical x N) = (∑ k ∈ range (N+1), f (x k)) / (N+1 : ℕ) := by
  rw [empirical, integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_eq_div]
  · intro k _
    exact integrable_dirac (by simp)

private lemma emp_value (x : ℕ → X) (N : ℕ) (U : Set X) [DecidablePred (· ∈ U)] :
    ((empirical x N) U).toReal =
      (((range (N+1)).filter fun k => x k ∈ U).card : ℝ) / (N+1 : ℕ) := by
  rw [empirical, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  congr 1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ENNReal.toReal_natCast]

private lemma geom_average (z : ℂ) (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    Tendsto (fun N : ℕ => (∑ k ∈ range (N+1), z ^ k) / (N+1 : ℕ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbound (N : ℕ) : ‖(∑ k ∈ range (N+1), z^k) / (N+1 : ℕ)‖ ≤
      (2 / ‖z-1‖) / (N+1 : ℕ) := by
    rw [geom_sum_eq h1, norm_div, norm_div]
    simp only [Complex.norm_natCast]
    gcongr
    calc ‖z^(N+1) - 1‖ ≤ ‖z^(N+1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, hz]; norm_num
  apply squeeze_zero (fun _ => norm_nonneg _) hbound
  have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact tendsto_const_nhds.div_atTop ht

variable {ι : Type*} [Fintype ι]

private lemma monomial_orbit (m : ι → ℤ) (x : UnitAddTorus ι) (k : ℕ) :
    UnitAddTorus.mFourier m (k • x) = (UnitAddTorus.mFourier m x) ^ k := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.smul_apply, fourier_apply,
    smul_comm (m _) k, AddCircle.toCircle_nsmul, Circle.coe_pow, ← Finset.prod_pow]

private lemma monomial_integral (m : ι → ℤ) (hm : m ≠ 0) :
    ∫ x : UnitAddTorus ι, UnitAddTorus.mFourier m x = 0 := by
  change (∫ x : ι → UnitAddCircle, ∏ i, fourier (m i) (x i)) = 0
  rw [integral_fintype_prod_volume_eq_prod]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by simpa [funext_iff] using hm
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact integral_eq_zero_of_add_right_eq_neg (g := ((1 / 2 / m i : ℝ) : UnitAddCircle))
    fun t => fourier_add_half_inv_index hi one_pos t

private lemma integral_lipschitz {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] :
    LipschitzWith 1 (fun f : C(Y,ℂ) => ∫ y, f y ∂μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have hf : Integrable (fun y => f y) μ := (BoundedContinuousFunction.mkOfCompact f).integrable μ
  have hg : Integrable (fun y => g y) μ := (BoundedContinuousFunction.mkOfCompact g).integrable μ
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← integral_sub hf hg]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := ‖f-g‖)
    (f := fun y => f y - g y) (ae_of_all _ fun y => (f-g).norm_coe_le_norm y)

private def orbitProbability (x : UnitAddTorus ι) (N : ℕ) : ProbabilityMeasure (UnitAddTorus ι) :=
  ⟨empirical (fun k : ℕ => k • x) N, inferInstance⟩

private def haarProbability (ι : Type*) [Fintype ι] : ProbabilityMeasure (UnitAddTorus ι) :=
  ⟨volume, inferInstance⟩

private theorem kronecker_weak (x : UnitAddTorus ι)
    (hx : ∀ m : ι → ℤ, m ≠ 0 → UnitAddTorus.mFourier m x ≠ 1) :
    Tendsto (orbitProbability x) atTop (𝓝 (haarProbability ι)) := by
  classical
  let μ := empirical (fun k : ℕ => k • x)
  let I (ν : Measure (UnitAddTorus ι)) (f : C(UnitAddTorus ι, ℂ)) := ∫ y, f y ∂ν
  have hint (ν : Measure (UnitAddTorus ι)) [IsFiniteMeasure ν] (f : C(UnitAddTorus ι, ℂ)) :
      Integrable f ν := (BoundedContinuousFunction.mkOfCompact f).integrable ν
  let S : Submodule ℂ C(UnitAddTorus ι, ℂ) := {
    carrier := {f | Tendsto (fun N => I (μ N) f) atTop (𝓝 (I volume f))}
    zero_mem' := by simp [I]
    add_mem' := by
      intro f g hf hg
      simpa only [Set.mem_ofPred_eq, I, ContinuousMap.add_apply,
        integral_add (hint _ _) (hint _ _)] using hf.add hg
    smul_mem' := by
      intro c f hf
      simpa only [Set.mem_ofPred_eq, I, ContinuousMap.smul_apply, smul_eq_mul,
        integral_const_mul] using hf.const_mul c }
  have hspan : Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    change Tendsto _ atTop (𝓝 (∫ y : UnitAddTorus ι, UnitAddTorus.mFourier m y))
    by_cases hm : m = 0
    · subst m; simp [I, UnitAddTorus.mFourier_zero, μ]
    · rw [monomial_integral m hm]
      simpa only [I, μ, emp_integral, monomial_orbit] using
        geom_average (UnitAddTorus.mFourier m x) (by simp only [UnitAddTorus.mFourier, fourier_apply, ContinuousMap.coe_mk,
          norm_prod, Circle.norm_coe, Finset.prod_const_one]) (hx m hm)
  have hclosed : IsClosed (S : Set C(UnitAddTorus ι, ℂ)) :=
    (LipschitzWith.uniformEquicontinuous (fun N => I (μ N)) 1
      (fun N => integral_lipschitz (μ N))).equicontinuous.isClosed_setOfPred_tendsto
      (integral_lipschitz volume).continuous
  have hall : ⊤ ≤ S := by
    rw [← UnitAddTorus.span_mFourier_closure_eq_top]
    exact (Submodule.topologicalClosure_minimal _ hspan hclosed)
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).2
  intro f
  exact hall (show f.toContinuousMap ∈ (⊤ : Submodule ℂ C(UnitAddTorus ι, ℂ)) from trivial)

/-- A rationally nonresonant frequency vector has no nontrivial monomial
equal to one. The sign here matches the upper endpoint test for a square gap. -/
theorem monomial_nonresonance (w : ι → ℝ)
    (hw : ∀ (m : ι → ℤ) (z : ℤ), (∑ i, (m i : ℝ) * w i) = z → m = 0) :
    ∀ m : ι → ℤ, m ≠ 0 →
      UnitAddTorus.mFourier m (fun i => ((-w i : ℝ) : UnitAddCircle)) ≠ 1 := by
  intro m hm he
  let t : ℝ := ∑ i, (m i : ℝ) * w i
  have heq :
      UnitAddTorus.mFourier m (fun i => ((-w i : ℝ) : UnitAddCircle)) =
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * ((-t : ℝ) : ℂ)) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
      Complex.ofReal_one, div_one, Complex.ofReal_neg]
    rw [← Complex.exp_sum]
    congr 1
    simp only [t, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      mul_neg, Finset.sum_neg_distrib]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp (heq.symm.trans he)
  have hnonzero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have htz : ((-t : ℝ) : ℂ) = z := by
    apply mul_left_cancel₀ hnonzero
    simpa [mul_comm] using hz
  have htz' : -t = z := by exact_mod_cast htz
  exact hm (hw m (-z) (by change t = _; push_cast; linarith))

/-- Frequencies in Jordan measurable regions along a nonresonant finite torus rotation. -/
theorem orbit_cell_frequency (w : ι → ℝ)
    (hw : ∀ (m : ι → ℤ) (z : ℤ), (∑ i, (m i : ℝ) * w i) = z → m = 0)
    (U : Set (UnitAddTorus ι)) (hU : volume (frontier U) = 0)
    [DecidablePred (· ∈ U)] :
    Tendsto (fun n : ℕ => (Nat.count
      (fun k : ℕ => k • (fun i => ((w i : ℝ) : UnitAddCircle)) ∈ U) n : ℝ) / n)
      atTop (𝓝 (volume U).toReal) := by
  let x : UnitAddTorus ι := fun i => (w i : UnitAddCircle)
  have hx : ∀ m : ι → ℤ, m ≠ 0 → UnitAddTorus.mFourier m x ≠ 1 := by
    have negNonres (m : ι → ℤ) (z : ℤ) (h : (∑ i, (m i : ℝ) * (-w i)) = z) : m = 0 := by
      apply hw m (-z)
      simp only [mul_neg,Finset.sum_neg_distrib] at h
      push_cast
      linarith only [h]
    simpa [x] using monomial_nonresonance (fun i => -w i) negNonres
  have hweak := kronecker_weak x hx
  have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hU
  have realLim := (ENNReal.tendsto_toReal (measure_ne_top volume U)).comp hp
  have step : Tendsto (fun n : ℕ => (Nat.count (fun k : ℕ => k • x ∈ U) (n+1) : ℝ) /
      (n+1 : ℕ)) atTop (𝓝 (volume U).toReal) := by
    change Tendsto (fun n => ((empirical (fun k : ℕ => k • x) n) U).toReal) atTop
      (𝓝 (volume U).toReal) at realLim
    simpa only [emp_value,Nat.count_eq_card_filter_range] using realLim
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp step

end
end NestedFloorTorus


noncomputable section
namespace NestedFloorBoundary
open Set MeasureTheory Filter
open scoped Topology ENNReal

abbrev Space := UnitAddTorus (Fin 3)
def rep (t : UnitAddCircle) : ℝ := AddCircle.equivIco 1 0 t

local instance : NullSingletonClass (volume : Measure UnitAddCircle) where
  measure_singleton x := by
    simpa using (AddCircle.volume_closedBall 1 (x := x) 0)

private lemma rep_meas : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

private lemma rep_inj : Function.Injective rep :=
  Subtype.val_injective.comp (AddCircle.equivIco 1 0).injective

private lemma rep_cont {u : UnitAddCircle} (hu : u≠0) : ContinuousAt rep u :=
  continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 (by simpa using hu))

lemma coord_cont {t : Space} (i : Fin 3) (hi : t i ≠ 0) :
    ContinuousAt (fun s : Space => rep (s i)) t := by
  have ev : ContinuousAt (fun s : Space => s i) t := (continuous_apply i).continuousAt
  exact (rep_cont hi).comp (f := fun s : Space => s i) ev

/-- Split off the shared last floor coordinate. Each section perpendicular to this axis
contains at most one point for each possible integral jump. -/
lemma plane_null (a : ℝ) (i : Fin 2) (q : ℤ) :
    volume {t : Space | rep (t 0) - a * rep (t i.succ) = (q:ℝ)} = 0 := by
  let U : Set (UnitAddCircle × (Fin 2 → UnitAddCircle)) :=
    {p | rep p.1 - a * rep (p.2 i) = (q:ℝ)}
  have measurableU : MeasurableSet U := by
    have hf : Measurable (fun p : UnitAddCircle × (Fin 2 → UnitAddCircle) =>
        rep p.1 - a * rep (p.2 i)) :=
      (rep_meas.comp measurable_fst).sub
        (measurable_const.mul (rep_meas.comp ((measurable_pi_apply i).comp measurable_snd)))
    exact hf (measurableSet_singleton (q : ℝ))
  have hv : (volume.prod volume) U = 0 := by
    rw [Measure.prod_apply_symm measurableU]
    have fibre (y : Fin 2 → UnitAddCircle) :
        volume ((fun x : UnitAddCircle => (x,y)) ⁻¹' U) = 0 := by
      apply Set.Subsingleton.measure_zero
      intro x hx x' hx'
      apply rep_inj
      change rep x-a*rep (y i)=(q:ℝ) at hx
      change rep x'-a*rep (y i)=(q:ℝ) at hx'
      linarith
    simp only [fibre,lintegral_zero]
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0
  have hpre : {t : Space | rep (t 0) - a * rep (t i.succ) = (q:ℝ)} = split ⁻¹' U := by
    ext t
    change (rep (t 0)-a*rep (t i.succ)=(q:ℝ)) ↔
      (rep (t 0)-a*rep (t ((0:Fin 3).succAbove i))=(q:ℝ))
    simp
  rw [hpre,(volume_preserving_piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0).measure_preimage_equiv U]
  exact hv

lemma eventually_regular (a : ℝ) (i : Fin 2) :
    ∀ᵐ t : Space, ∀ q : ℤ, rep (t 0)-a*rep (t i.succ) ≠ q := by
  apply ae_all_iff.mpr
  intro q
  rw [ae_iff]
  simpa only [not_not] using plane_null a i q

/-- All floors are locally constant at every non-integral continuous input. -/
private lemma floor_local {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (hx : ContinuousAt f x) (off : ∀ q : ℤ, f x ≠ q) :
    ∀ᶠ t in 𝓝 x, ⌊f t⌋=⌊f x⌋ := by
  have lo : (⌊f x⌋:ℝ)< f x := lt_of_le_of_ne (Int.floor_le _) (off _).symm
  have intvl := Ioo_mem_nhds lo (Int.lt_floor_add_one (f x))
  filter_upwards [hx intvl] with y hy
  exact Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩

def diff (t : Space) : ℤ :=
  ⌊rep (t 0)-Real.sqrt 3*rep (t 1)⌋ - ⌊rep (t 0)-Real.sqrt 2*rep (t 2)⌋

theorem sign_frontier_null (P : ℤ → Prop) :
    volume (frontier {t : Space | P (diff t)}) = 0 := by
  have seams (i : Fin 3) : ∀ᵐ t : Space, t i ≠ 0 :=
    Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure UnitAddCircle)) i 0
  apply compl_mem_ae_iff.mp
  filter_upwards [seams 0,seams 1,seams 2,eventually_regular (Real.sqrt 3) 0,
    eventually_regular (Real.sqrt 2) 1] with t h0 h1 h2 ha hb
  have hc (i : Fin 3) (hi : t i≠0) : ContinuousAt (fun s : Space => rep (s i)) t :=
    coord_cont i hi
  have constdiff : ∀ᶠ s in 𝓝 t, diff s=diff t := by
    filter_upwards [floor_local ((hc 0 h0).sub (continuousAt_const.mul (hc 1 h1))) ha,
      floor_local ((hc 0 h0).sub (continuousAt_const.mul (hc 2 h2))) hb] with s hs ht
    exact congrArg₂ (·-·) hs ht
  intro h
  rw [frontier_eq_closure_inter_closure] at h
  by_cases pt : P (diff t)
  · exact (mem_closure_iff_frequently.mp h.2)
      (constdiff.mono fun s hs => by simpa [hs] using pt)
  · exact (mem_closure_iff_frequently.mp h.1)
      (constdiff.mono fun s hs => by simpa [hs] using pt)

end NestedFloorBoundary
end


noncomputable section
namespace NestedFloorAssembly
open Set MeasureTheory Filter NestedFloor NestedFloorBoundary OMA.S_oeis_a259725
open scoped Topology ENNReal
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by rw [AddCircle.measure_univ]; simp⟩

def w : Fin 3 → ℝ := ![Real.sqrt 2 * Real.sqrt 3,Real.sqrt 2,Real.sqrt 3]
def signSet (P : ℤ → Prop) : Set Space := {t | P (diff t)}
def mass (P : ℤ → Prop) : ℝ := (volume (signSet P)).toReal

lemma independent (m : Fin 3 → ℤ) (z : ℤ) (h : (∑ i, (m i : ℝ) * w i) = z) : m = 0 := by
  have he : (m 1 : ℝ)*Real.sqrt 2 + (m 2 : ℝ)*Real.sqrt 3 + (m 0 : ℝ)*(Real.sqrt 2*Real.sqrt 3)=z := by
    simp [Fin.sum_univ_succ,w] at h
    linear_combination h
  by_contra hm
  have neg : ¬(m 1=0 ∧ m 2=0 ∧ m 0=0) := by
    rintro ⟨i,j,k⟩
    apply hm
    funext l
    fin_cases l <;> assumption
  exact no_integral_mode (by tauto : m 1≠0 ∨ m 2≠0 ∨ m 0≠0) he

lemma rep_cast (t : ℝ) : rep (t : UnitAddCircle) = Int.fract t := by
  change (AddCircle.equivIco 1 0 (QuotientAddGroup.mk t) : ℝ)=_
  simp

lemma onOrbit (k : ℕ) : diff (k • (fun i => (w i : UnitAddCircle))) = f k := by
  rw [registered_coordinates]
  have rule (i : Fin 3) : rep ((k • (fun j => (w j : UnitAddCircle))) i) = Int.fract (w i*k) := by
    change rep (k • (w i : UnitAddCircle)) = _
    rw [←AddCircle.coe_nsmul,nsmul_eq_mul,rep_cast,mul_comm]
  simp only [diff,rule,cellValue] <;> rfl

lemma raw_density (P : ℤ → Prop) [DecidablePred P] :
    Tendsto (fun n : ℕ => (Nat.count (fun k => P (f k)) n : ℝ)/n) atTop (𝓝 (mass P)) := by
  classical
  have key := NestedFloorTorus.orbit_cell_frequency w independent (signSet P) (sign_frontier_null P)
  simpa only [signSet,Set.mem_setOf_eq,onOrbit,mass] using key

lemma density_positive_indices (P : ℤ → Prop) [DecidablePred P] :
    Tendsto (fun n : ℕ => (Nat.count (fun k => 0<k ∧ P (f k)) n : ℝ)/n) atTop (𝓝 (mass P)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (tendsto_add_atTop_iff_nat 1).mpr (raw_density P)
  let c : ℕ := if P (f 0) then 1 else 0
  have term (n : ℕ) : Nat.count (fun k => 0<k ∧ P (f k)) (n+1) + c =
      Nat.count (fun k => P (f k)) (n+1) := by
    rw [Nat.count_succ' (fun k => 0<k ∧ P (f k)), Nat.count_succ' (fun k => P (f k))]
    simp [c]
  have hc := (tendsto_const_div_atTop_nhds_zero_nat (c:ℝ)).comp (tendsto_add_atTop_nat 1)
  have hh := h.sub hc
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards with n
  have ct : (Nat.count (fun k => 0<k ∧ P (f k)) (n+1):ℝ) + c =
      (Nat.count (fun k => P (f k)) (n+1):ℝ) := by exact_mod_cast term n
  simp only [Pi.sub_apply,Function.comp_apply,← sub_div,←ct,add_sub_cancel_right]

private lemma rep_in {t : ℝ} (ht : 0<t) (ht' : t<1) :
    rep (t : UnitAddCircle) = t ∧ (t : UnitAddCircle) ≠ 0 := by
  have hr := (rep_cast t).trans (Int.fract_eq_self.mpr ⟨ht.le,ht'⟩)
  refine ⟨hr,?_⟩
  intro hc
  have hzero := rep_cast (0:ℝ)
  simp at hzero
  rw [hc,hzero] at hr
  linarith

private lemma pos_from_rectangle (P : ℤ → Prop) (I J : Set ℝ) (hI : IsOpen I) (hJ : IsOpen J)
    (x y : ℝ) (hx : x ∈ I) (hy : y ∈ J)
    (hx0 : 0<x) (hx1 : x<1) (hy0 : 0<y) (hy1 : y<1)
    (hg : ∀ {a b c : ℝ}, a ∈ I → b ∈ J → middleBox c → P (cellValue a b c)) : 0 < mass P := by
  let t : Space := ![((1/3:ℝ):UnitAddCircle),(x:UnitAddCircle),(y:UnitAddCircle)]
  have hx' := rep_in hx0 hx1
  have hy' := rep_in hy0 hy1
  have hz' := rep_in (t:=1/3) (by norm_num) (by norm_num)
  have cont (i : Fin 3) (hi : t i≠0) : ContinuousAt (fun p : Space => rep (p i)) t :=
    coord_cont i hi
  have contX := cont 1 (by simpa [t] using hx'.2)
  have contY := cont 2 (by simpa [t] using hy'.2)
  have contZ := cont 0 (by simpa [t] using hz'.2)
  have nh : signSet P ∈ 𝓝 t := by
    have nx := contX (hI.mem_nhds (by simpa [t,hx'.1] using hx))
    have ny := contY (hJ.mem_nhds (by simpa [t,hy'.1] using hy))
    have nz := contZ (isOpen_Ioo.mem_nhds (show middleBox (rep (t 0)) by
      simp only [t,Matrix.cons_val_zero,hz'.1,middleBox,Set.mem_Ioo];norm_num))
    filter_upwards [nx,ny,nz] with p px py pz
    exact hg px py pz
  have positive := (isOpen_interior : IsOpen (interior (signSet P))).measure_pos volume
    ⟨t,mem_interior_iff_mem_nhds.mpr nh⟩
  exact ENNReal.toReal_pos ((lt_of_lt_of_le positive (measure_mono interior_subset)).ne')
    (measure_ne_top _ _)

def low : Set ℝ := Ioo 0 (1/16)
def high : Set ℝ := Ioo (3/4) (7/8)

lemma three_positive : 0 < mass (0<·) ∧ 0 < mass (·=0) ∧ 0 < mass (·<0) := by
  have vl : (1/32:ℝ) ∈ low := by norm_num [low]
  have vh : (4/5:ℝ) ∈ high := by norm_num [high]
  constructor
  · exact pos_from_rectangle _ low high isOpen_Ioo isOpen_Ioo _ _ vl vh
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun hx hy hz => (box_signs hz).1 hx hy)
  constructor
  · exact pos_from_rectangle _ low low isOpen_Ioo isOpen_Ioo _ _ vl vl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun hx hy hz => (box_signs hz).2.1 hx hy)
  · exact pos_from_rectangle _ high low isOpen_Ioo isOpen_Ioo _ _ vh vl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun hx hy hz => (box_signs hz).2.2 hx hy)

lemma sum_mass : mass (0<·)+mass (·=0)+mass (·<0)=1 := by
  have partition (n : ℕ) : Nat.count (fun k => 0<f k) n + Nat.count (fun k => f k=0) n +
      Nat.count (fun k => f k<0) n = n := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Nat.count_succ]
      rcases lt_trichotomy (f n) 0 with hl|he|hg
      · simp [hl,hl.ne,hl.not_gt];omega
      · simp [he];omega
      · simp [hg,hg.ne',hg.not_gt];omega
  have lim := ((raw_density (0<·)).add (raw_density (·=0))).add (raw_density (·<0))
  apply tendsto_nhds_unique lim
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Pi.add_apply,←add_div,←Nat.cast_add,partition]
  field_simp

end NestedFloorAssembly
end

open NestedFloor NestedFloorAssembly

theorem OMA.solution : type_of% @OMA.S_oeis_a259725.main :=
  main_of_densities three_positive.1 three_positive.2.1 three_positive.2.2 sum_mass
    (density_positive_indices (0 < ·)) (density_positive_indices (· = 0))
    (density_positive_indices (· < 0))
