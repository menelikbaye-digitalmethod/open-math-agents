import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R1
import Mathlib

/-!
# Davies finite-point certificate

This reduction separates the measurable independence-density estimate of
Davies, Theorem 8.1, from the feasible-primal direction of the
DeCorte–de Oliveira Filho–Vallentin characterization in Appendix A.

The proof derives finite nonnegative multipliers by convex separation.
It replaces the thick copositive forms by finite rational-site matrices
using uniform radial quadrature and clears all denominators with one
integer scale, preserving the coefficient mass and Boolean copositivity.

Reference: J. Davies, *Measurable obstructions for unmeasurable colourings*,
arXiv:2610.12301, Sections 2 and 8 and Appendix A.
-/

section
open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace Davies704.PublicQuadrature

/-- Away from zero separation, perturbing a distance changes a continuous
decaying radial kernel uniformly over all nonnegative frequencies. -/
theorem uniform_dilations {K : ℝ → ℝ} (cont : Continuous K)
    (decay : Tendsto K atTop (𝓝 0)) {r : ℝ} (hr : 0 < r)
    {rn : ℕ → ℝ} (conv : Tendsto rn atTop (𝓝 r)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → |K (rn n*t)-K (r*t)| < ε := by
  obtain ⟨A,hA⟩ := (Metric.tendsto_nhds.mp decay (ε/2) (half_pos he)).exists_forall_of_atTop
  let T := max A 1 / (r/2)
  have hT : 0 < T := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (half_pos hr)
  have thresh : A ≤ r/2*T := by
    dsimp [T]; rw [mul_div_cancel₀ _ (half_pos hr).ne']; exact le_max_left _ _
  let C := (r+1)*T
  obtain ⟨δ,hδ,modulus⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 C) cont.continuousOn) ε he
  filter_upwards [(tendsto_order.mp conv).1 _ (half_lt_self hr),
    (tendsto_order.mp conv).2 _ (lt_add_one r),
    Metric.tendsto_nhds.mp conv (δ/T) (div_pos hδ hT)] with n lower upper close
  intro t ht
  by_cases hsmall : t ≤ T
  · have range {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ r+1) : u*t ∈ Icc 0 C :=
      ⟨mul_nonneg lo ht,mul_le_mul hi hsmall ht (by linarith)⟩
    apply modulus _ (range ((half_pos hr).trans lower).le upper.le) _ (range hr.le (by linarith))
    rw [Real.dist_eq, ← sub_mul,abs_mul,abs_of_nonneg ht]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsmall (abs_nonneg _))
    exact (lt_div_iff₀ hT).mp close
  · have rt : r/2*T ≤ rn n*t := mul_le_mul lower.le (le_of_not_ge hsmall) hT.le
      ((half_pos hr).trans lower).le
    have rt' : r/2*T ≤ r*t := mul_le_mul (half_le_self hr.le) (le_of_not_ge hsmall) hT.le hr.le
    have f := hA _ (thresh.trans rt)
    have g := hA _ (thresh.trans rt')
    simp only [Real.dist_eq,sub_zero] at f g
    exact (abs_sub _ _).trans_lt (by linarith)

/-- Finite-measure radial quadrature: almost-everywhere convergence of sampled
positive separations implies uniform-in-frequency convergence of the integrals.
The frequency may vary arbitrarily with the sample index. -/
theorem uniform_radial_integrals {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {K : ℝ → ℝ} (cont : Continuous K) (decay : Tendsto K atTop (𝓝 0))
    {M : ℝ} (bound : ∀ x, |K x| ≤ M) {r : X → ℝ} {rn : ℕ → X → ℝ}
    (meas : Measurable r) (measn : ∀ n, Measurable (rn n))
    (approx : ∀ᵐ x ∂μ, 0 < r x ∧ Tendsto (fun n => rn n x) atTop (𝓝 (r x)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
      |(∫ x, K (rn n x*t) ∂μ) - ∫ x, K (r x*t) ∂μ| < ε := by
  classical
  let err (n : ℕ) (t : ℝ) := (∫ x, K (rn n x*t) ∂μ) - ∫ x, K (r x*t) ∂μ
  let τ (n : ℕ) := if h : ∃ t : ℝ, 0 ≤ t ∧ ε ≤ |err n t| then h.choose else 0
  have hτ (n) : 0 ≤ τ n := by dsimp [τ]; split_ifs with h; exact h.choose_spec.1; rfl
  let F (n : ℕ) (x : X) := K (rn n x*τ n)-K (r x*τ n)
  have iK {v : X → ℝ} (hv : Measurable v) (t : ℝ) : Integrable (fun x => K (v x*t)) μ :=
    (integrable_const M).mono' ((cont.measurable.comp (hv.mul_const t)).aestronglyMeasurable)
      (ae_of_all _ fun x => bound _)
  have iF (n) : Integrable (F n) μ := (iK (measn n) _).sub (iK meas _)
  have lim := tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => (0:ℝ))
    (fun _ => M+M) (fun n => (iF n).aestronglyMeasurable) (integrable_const _) (fun n =>
      ae_of_all _ (fun x => (abs_sub _ _).trans (add_le_add (bound _) (bound _)))) (by
      filter_upwards [approx] with x hx
      apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [uniform_dilations cont decay hx.1 hx.2 hη] with n hn
      simpa [F,Real.dist_eq] using hn (τ n) (hτ n))
  simp only [integral_zero] at lim
  filter_upwards [Metric.tendsto_nhds.mp lim ε he] with n h
  have chosen : |err n (τ n)| < ε := by
    rw [Real.dist_eq,sub_zero] at h
    simpa only [F,err,integral_sub (iK (measn n) _) (iK meas _)] using h
  intro t ht
  by_contra! bad
  have ex : ∃ t : ℝ, 0 ≤ t ∧ ε ≤ |err n t| := ⟨t,ht,bad⟩
  rw [show τ n = ex.choose by simp [τ,ex]] at chosen
  exact (not_lt_of_ge ex.choose_spec.2) chosen

section Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Two independent draws have positive separation almost everywhere when
the second distribution has zero mass on single points. -/
theorem ae_positive_distance (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass ν] : ∀ᵐ z ∂μ.prod ν, 0 < dist z.1 z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const
    (measurable_fst.dist measurable_snd))).mpr
  exact ae_of_all _ (fun x => (ν.ae_ne x).mono (fun y hy => dist_pos.mpr hy.symm))

theorem quantize_mem {D : Set X} {x₀ : X} (hx₀ : x₀ ∈ D) (n : ℕ) (x : X) :
    SimpleFunc.approxOn id measurable_id D x₀ hx₀ n x ∈ D :=
  SimpleFunc.approxOn_mem measurable_id hx₀ n x

theorem quantize_tendsto {D : Set X} {x₀ : X} (hx₀ : x₀ ∈ D) (dense : Dense D) (x : X) :
    Tendsto (fun n => SimpleFunc.approxOn id measurable_id D x₀ hx₀ n x) atTop (𝓝 x) :=
  SimpleFunc.tendsto_approxOn measurable_id hx₀ (dense x)

/-- A thick radial pair integral can be approximated uniformly over all
frequencies by evaluating its kernel at finitely many quantized sites in D.
The same quantizers work for every pair of finite atomless measures. -/
theorem uniform_pair_quadrature {D : Set X} {x₀ : X} (hx₀ : x₀ ∈ D) (dense : Dense D)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass ν]
    {K : ℝ → ℝ} (cont : Continuous K) (decay : Tendsto K atTop (𝓝 0))
    {M : ℝ} (bound : ∀ x, |K x| ≤ M) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
        |(∫ z : X × X, K (dist (SimpleFunc.approxOn id measurable_id D x₀ hx₀ n z.1) (SimpleFunc.approxOn id measurable_id D x₀ hx₀ n z.2)*t) ∂μ.prod ν) -
         ∫ z : X × X, K (dist z.1 z.2*t) ∂μ.prod ν| < ε := by
  apply uniform_radial_integrals (μ.prod ν) cont decay bound
    (measurable_fst.dist measurable_snd) (fun n =>
      (((SimpleFunc.approxOn id measurable_id D x₀ hx₀ n).measurable.comp measurable_fst).dist
        ((SimpleFunc.approxOn id measurable_id D x₀ hx₀ n).measurable.comp measurable_snd))) _ he
  exact (ae_positive_distance μ ν).mono (fun z hz =>
    ⟨hz,(quantize_tendsto hx₀ dense z.1).dist (quantize_tendsto hx₀ dense z.2)⟩)

end Metric

section FiniteLabels
variable {X Y F G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype F] [Fintype G]

/-- Integrate any scalar function of a finite label by weighting each value by its fiber mass. -/
theorem integral_finite_label_of_fibers (μ : Measure X) [IsFiniteMeasure μ]
    (q : X → F) (hq : ∀ a, MeasurableSet (q ⁻¹' {a})) (f : F → ℝ) :
    (∫ x, f (q x) ∂μ) = ∑ a, μ.real (q ⁻¹' {a}) * f a := by
  classical
  let term (a : F) : X → ℝ := (q ⁻¹' {a}).indicator (fun _ => f a)
  have sum_eq (x : X) : f (q x) = ∑ a, term a x := by
    simp [term, Set.indicator]
  have integ (a : F) : Integrable (term a) μ := (integrable_const _).indicator (hq a)
  simp_rw [sum_eq]
  rw [integral_finsetSum _ (fun a _ => integ a)]
  apply Finset.sum_congr rfl
  intro a _
  simp [term, integral_indicator (hq a), smul_eq_mul]

theorem integral_finite_label [MeasurableSpace F] [MeasurableSingletonClass F]
    (μ : Measure X) [IsFiniteMeasure μ] {q : X → F} (hq : Measurable q) (f : F → ℝ) :
    (∫ x, f (q x) ∂μ) = ∑ a, μ.real (q ⁻¹' {a}) * f a :=
  integral_finite_label_of_fibers μ q (fun a => hq (measurableSet_singleton a)) f

theorem label_mass_sum (μ : Measure X) [IsFiniteMeasure μ]
    (q : X → F) (hq : ∀ a, MeasurableSet (q ⁻¹' {a})) :
    (∑ a, μ.real (q ⁻¹' {a})) = μ.real univ := by
  simpa using (integral_finite_label_of_fibers μ q hq (fun _ => 1)).symm

/-- For two independent labels, the coefficient of a finite kernel is the product of fiber masses. -/
theorem integral_prod_finite_label_of_fibers (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (q : X → F) (r : Y → G)
    (hq : ∀ a, MeasurableSet (q ⁻¹' {a})) (hr : ∀ b, MeasurableSet (r ⁻¹' {b}))
    (K : F → G → ℝ) :
    (∫ z : X × Y, K (q z.1) (r z.2) ∂(μ.prod ν)) =
      ∑ a, ∑ b, μ.real (q ⁻¹' {a}) * ν.real (r ⁻¹' {b}) * K a b := by
  classical
  let Q (z : X × Y) : F × G := (q z.1, r z.2)
  have fiber (k : F × G) : Q ⁻¹' {k} = (q ⁻¹' {k.1}) ×ˢ (r ⁻¹' {k.2}) := by
    ext z
    simp [Q, Prod.ext_iff]
  have hQ (k : F × G) : MeasurableSet (Q ⁻¹' {k}) := fiber k ▸ (hq k.1).prod (hr k.2)
  have eq := integral_finite_label_of_fibers (μ.prod ν) Q hQ (fun k => K k.1 k.2)
  simpa [Q, Fintype.sum_prod_type, fiber, measureReal_def, Measure.prod_prod] using eq

theorem integral_prod_finite_label [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q : X → F} {r : Y → G} (hq : Measurable q) (hr : Measurable r) (K : F → G → ℝ) :
    (∫ z : X × Y, K (q z.1) (r z.2) ∂(μ.prod ν)) =
      ∑ a, ∑ b, μ.real (q ⁻¹' {a}) * ν.real (r ⁻¹' {b}) * K a b :=
  integral_prod_finite_label_of_fibers μ ν q r (fun a => hq (measurableSet_singleton a))
    (fun b => hr (measurableSet_singleton b)) K
end FiniteLabels

section Compression
variable {U A : Type*} [Fintype U] [Fintype A]

/-- Evaluate a kernel on the common sites by summing over pairs of blocks instead. -/
theorem compressed_kernel (Z : Matrix U U ℝ) (w : U → A → ℝ) (K : A → A → ℝ) :
    (∑ a, ∑ b, (∑ u, ∑ v, Z u v * w u a * w v b) * K a b) =
      ∑ u, ∑ v, Z u v * (∑ a, ∑ b, w u a * w v b * K a b) := by
  have swap : (∑ i : A × A, ∑ j : U × U, Z j.1 j.2 * w j.1 i.1 * w j.2 i.2 * K i.1 i.2) =
      ∑ j : U × U, ∑ i : A × A, Z j.1 j.2 * w j.1 i.1 * w j.2 i.2 * K i.1 i.2 :=
    Finset.sum_comm
  simpa only [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type, mul_assoc]
    using swap

theorem compressed_quadratic (Z : Matrix U U ℝ) (w : U → A → ℝ) (x : A → ℝ) :
    (∑ a, ∑ b, (∑ u, ∑ v, Z u v * w u a * w v b) * x a * x b) =
      ∑ u, ∑ v, Z u v * (∑ a, w u a * x a) * (∑ b, w v b * x b) := by
  have eval := compressed_kernel Z w (fun a b => x a * x b)
  calc
    _ = ∑ u, ∑ v, Z u v * (∑ a, ∑ b, w u a * w v b * (x a * x b)) := by
      simpa only [mul_assoc] using eval
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      have term (a b : A) : w u a * w v b * (x a * x b) = (w u a * x a) * (w v b * x b) := by ring
      simp_rw [term, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

end Compression

private theorem matrix_error {U : Type*} [Fintype U] (Z A B : U → U → ℝ)
    {η : ℝ} (h : ∀ u v, |A u v-B u v| ≤ η) :
    |(∑ u, ∑ v, Z u v*A u v) - ∑ u, ∑ v, Z u v*B u v| ≤
      (∑ u, ∑ v, |Z u v|)*η := by
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun v _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h u v) (abs_nonneg _)))

/-- Finite-point extraction for a thick certificate on a separable metric
space. Any dense set of allowed sites suffices. The total at zero is exact
and accuracy holds simultaneously at all nonnegative frequencies. -/
theorem thick_finite_extraction {X U : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [Fintype U]
    {D : Set X} {x₀ : X} (hx₀ : x₀ ∈ D) (dense : Dense D)
    (μ : U → Measure X) [∀ u, IsFiniteMeasure (μ u)] [∀ u, NullSingletonClass (μ u)]
    (Z : Matrix U U ℝ) (cp : ∀ x : U → ℝ, (∀ u, 0 ≤ x u) → 0 ≤ ∑ u, ∑ v, Z u v*x u*x v)
    {K : ℝ → ℝ} (cont : Continuous K) (decay : Tendsto K atTop (𝓝 0))
    {M : ℝ} (bound : ∀ x, |K x| ≤ M) {ε : ℝ} (he : 0 < ε) :
    ∃ (A : Finset X) (W : Matrix A A ℝ), (↑A : Set X) ⊆ D ∧ (∀ x : A → ℝ, (∀ a, 0 ≤ x a) → 0 ≤ ∑ a, ∑ b, W a b*x a*x b) ∧
      (∑ a, ∑ b, W a b) = ∑ u, ∑ v, Z u v*((μ u).real univ)*((μ v).real univ) ∧
      ∀ t : ℝ, 0 ≤ t →
        |(∑ a, ∑ b, W a b * K (dist (a:X) (b:X)*t)) -
          ∑ u, ∑ v, Z u v *
            ∫ z : X × X, K (dist z.1 z.2*t) ∂(μ u).prod (μ v)| < ε := by
  classical
  let C := ∑ u, ∑ v, |Z u v|
  have cpos : 0 < C+1 := by dsimp [C]; positivity
  let η := ε/(C+1)
  have hη : 0 < η := div_pos he cpos
  let Q (n : ℕ) := SimpleFunc.approxOn id measurable_id D x₀ hx₀ n
  let truePair (u v : U) (t : ℝ) :=
    ∫ z : X × X, K (dist z.1 z.2*t) ∂(μ u).prod (μ v)
  let approxPair (n : ℕ) (u v : U) (t : ℝ) :=
    ∫ z : X × X, K (dist (Q n z.1) (Q n z.2)*t) ∂(μ u).prod (μ v)
  have all : ∀ᶠ n : ℕ in atTop, ∀ u v t, 0 ≤ t →
        |approxPair n u v t - truePair u v t| < η :=
    eventually_all.mpr (fun u => eventually_all.mpr (fun v =>
      uniform_pair_quadrature hx₀ dense (μ u) (μ v) cont decay bound hη))
  obtain ⟨n,good⟩ := all.exists
  let A := (Q n).range
  let label (x : X) : A := ⟨Q n x,(Q n).mem_range_self x⟩
  have ml : Measurable label := (Q n).measurable.subtype_mk
  let w (u : U) (a : A) := (μ u).real (label ⁻¹' {a})
  let W (a b : A) := (∑ u, ∑ v, Z u v * w u a * w v b)
  have exactPair (t : ℝ) : (∑ a, ∑ b, W a b*K (dist (a:X) (b:X)*t)) =
      ∑ u, ∑ v, Z u v*approxPair n u v t := by
    dsimp only [W]
    rw [compressed_kernel]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    exact (integral_prod_finite_label (μ u) (μ v) ml ml
      (fun a b : A => K (dist (a:X) (b:X)*t))).symm
  refine ⟨A,W,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨x,rfl⟩ := SimpleFunc.mem_range.mp ha
    exact quantize_mem hx₀ n x
  · intro x hx
    rw [show (∑ a, ∑ b, W a b*x a*x b) = _ from compressed_quadratic Z w x]
    exact cp _ (fun u => Finset.sum_nonneg (fun a _ => mul_nonneg measureReal_nonneg (hx a)))
  · have sm (u : U) : (∑ a, w u a) = (μ u).real univ :=
      label_mass_sum (μ u) label (fun a => ml (measurableSet_singleton a))
    simpa only [W, mul_one, sm] using compressed_quadratic Z w (fun _ => 1)
  · intro t ht
    rw [exactPair]
    refine (matrix_error Z (fun u v => approxPair n u v t) (fun u v => truePair u v t)
      (fun u v => (good u v t ht).le)).trans_lt ?_
    change C*(ε/(C+1)) < ε
    rw [← mul_div_assoc, div_lt_iff₀ cpos]
    linarith

theorem ratPoint_dense (d : ℕ) : DenseRange (fun q : Fin d → ℚ => WithLp.toLp 2 (fun i => (q i : ℝ))) := by
  let T := (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).symm
  exact T.surjective.denseRange.comp
    (DenseRange.piMap (fun _ : Fin d => (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ))))
    T.continuous

end Davies704.PublicQuadrature
end

section
open Filter Set MeasureTheory
open scoped Topology
open Davies704.PublicQuadrature

namespace Davies704.PublicExtraction

theorem positive_subset {A : Type*} [Fintype A] {W : Matrix A A ℝ}
    (cp : ∀ x : A → ℝ, (∀ a, 0 ≤ x a) → 0 ≤ ∑ a, ∑ b, W a b*x a*x b)
    (S : Finset A) : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, W a b := by
  classical
  let x : A → ℝ := fun a => if a ∈ S then 1 else 0
  have row (a : A) : (∑ b, W a b*x a*x b) = if a ∈ S then ∑ b ∈ S, W a b else 0 := by
    by_cases h : a ∈ S <;> simp [x,h,mul_ite,Finset.sum_ite_mem]
  have pos (a) : 0 ≤ x a := by dsimp [x]; split <;> norm_num
  simpa [row,Finset.sum_ite_mem] using cp x pos

theorem thick_bound {d n : ℕ} (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ u, IsFiniteMeasure (μ u)] (Z : Matrix (Fin n) (Fin n) ℝ)
    {K : ℝ → ℝ} (bound : ∀ x, |K x| ≤ 1) :
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t →
      |∑ u, ∑ v, Z u v * ∫ z, K (dist z.1 z.2*t) ∂(μ u).prod (μ v)| ≤ M := by
  refine ⟨∑ u, ∑ v, |Z u v| * ((μ u).prod (μ v)).real univ,?_⟩
  intro t _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro u _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro v _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [one_mul,Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := (μ u).prod (μ v))
    (f := fun z => K (dist z.1 z.2*t)) (C := (1:ℝ)) (ae_of_all _ (fun _ => bound _)))

/-- A nonnegative multiple of one thick test is replaced by one Boolean
copositive test on rational sites, with its value at zero preserved. -/
theorem rational_approximation {d n : ℕ} (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ u, IsFiniteMeasure (μ u)] [∀ u, NullSingletonClass (μ u)]
    (Z : Matrix (Fin n) (Fin n) ℝ)
    (cp : ∀ x : Fin n → ℝ, (∀ u, 0 ≤ x u) → 0 ≤ ∑ u, ∑ v, Z u v*x u*x v)
    {K R : ℝ → ℝ} (cont : Continuous K) (decay : Tendsto K atTop (𝓝 0))
    (bound : ∀ x, |K x| ≤ 1) (hK : K 0 = 1)
    (repr : ∀ t, R t = ∑ u, ∑ v, Z u v * ∫ z, K (dist z.1 z.2*t) ∂(μ u).prod (μ v))
    {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ (A : Finset (EuclideanSpace ℝ (Fin d))) (W : Matrix A A ℝ),
      (↑A : Set _) ⊆ range (fun q : Fin d → ℚ => (WithLp.toLp 2 (fun i => (q i : ℝ)) : EuclideanSpace ℝ (Fin d))) ∧
      (∀ S : Finset A, 0 ≤ ∑ a ∈ S, ∑ b ∈ S, W a b) ∧ (∑ a, ∑ b, W a b) = c*R 0 ∧
      ∀ t : ℝ, 0 ≤ t → |(∑ a, ∑ b, W a b * K (dist (a:EuclideanSpace ℝ (Fin d)) b*t)) - c*R t| < ε := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let site : (Fin d → ℚ) → E := fun q => WithLp.toLp 2 (fun i => (q i : ℝ))
  let Z' (u v : Fin n) := c*Z u v
  have cp' (x : Fin n → ℝ) (hx : ∀ u, 0 ≤ x u) : 0 ≤ ∑ u, ∑ v, Z' u v*x u*x v := by
    simpa only [Z',Finset.mul_sum,mul_assoc] using mul_nonneg hc (cp x hx)
  obtain ⟨A,W,sites,cone,total,acc⟩ := thick_finite_extraction
    (show site (fun _ => 0) ∈ range site from ⟨_,rfl⟩) (ratPoint_dense d) μ Z' cp'
    cont decay bound he
  have scaled (t : ℝ) : (∑ u, ∑ v, Z' u v *
      ∫ z, K (dist z.1 z.2*t) ∂(μ u).prod (μ v)) = c*R t := by
    rw [repr t]; simp only [Z',Finset.mul_sum,mul_assoc]
  refine ⟨A,W,sites,positive_subset cone,?_,?_⟩
  · rw [total,← scaled 0]
    have pm (u v : Fin n) : ((μ u).prod (μ v)) (univ : Set (E × E)) =
        μ u univ * μ v univ := by rw [← univ_prod_univ,Measure.prod_prod]
    simp [hK,measureReal_def,pm,ENNReal.toReal_mul,mul_assoc]
  · intro t ht; rw [← scaled t]; exact acc t ht

end Davies704.PublicExtraction
end

section
open Set

namespace Davies704.PublicDuality

private theorem affine_slope_nonneg {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ t*a+b) : 0 ≤ a := by
  by_contra! neg
  have mul : ((|b|+1)/(-a))*a = -(|b|+1) := by field_simp [neg.ne]
  have bound := h ((|b|+1)/(-a)) (div_nonneg (by positivity) (neg_pos.mpr neg).le)
  rw [mul] at bound
  linarith [le_abs_self b]

private theorem expand {ι : Type*} [Fintype ι] [DecidableEq ι] (f : StrongDual ℝ (((ι → ℝ) × ℝ × ℝ)))
    (r : ι → ℝ) (k z : ℝ) :
    f (r,k,z) = (∑ i, r i * f (Pi.single i 1,0,0)) + k*f (0,1,0) + z*f (0,0,1) := by
  let e (i : ι) : ((ι → ℝ) × ℝ × ℝ) := (Pi.single i 1,0,0)
  have eqn : (r,k,z) = (∑ i, r i • e i) + k • (0,1,0) + z • (0,0,1) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change r = (∑ i, r i • e i).1 + _ + _
      simpa [e,Prod.fst_sum] using pi_eq_sum_univ' r
    · simp [e,Prod.snd_sum]
    · simp [e,Prod.snd_sum]
  rw [eqn,map_add,map_add,map_sum]
  simp only [map_smul,smul_eq_mul,e]

/-- Strong duality of each finite hierarchy: the compact convex moment set is strictly separated
from the orthant with zero distance moment and objective at least the proposed threshold. -/
theorem finite_moment_separation {ι : Type*} [Fintype ι] {S : Set (((ι → ℝ) × ℝ × ℝ))} {T : ℝ}
    (compact : IsCompact S) (conv : Convex ℝ S) (origin : 0 ∈ S) (hT : 0 < T)
    (primal : ∀ X ∈ S, (∀ i, 0 ≤ X.1 i) → X.2.1 = 0 → X.2.2 < T) :
    ∃ (c : ι → ℝ) (a cost : ℝ), (∀ i, 0 ≤ c i) ∧ cost < T ∧
      ∀ X ∈ S, X.2.2 ≤ cost + a*X.2.1 - ∑ i, c i*X.1 i := by
  classical
  let Q : Set (((ι → ℝ) × ℝ × ℝ)) := Ici 0 ×ˢ ({0}:Set ℝ) ×ˢ Ici T
  have cvQ : Convex ℝ Q := (convex_Ici (0:ι→ℝ)).prod ((convex_singleton 0).prod (convex_Ici T))
  have clQ : IsClosed Q := isClosed_Ici.prod (isClosed_singleton.prod isClosed_Ici)
  have disj : Disjoint S Q := by
    rw [Set.disjoint_left]
    intro x hx hq
    exact (primal x hx hq.1 hq.2.1).not_ge hq.2.2
  obtain ⟨f,u,v,hs,hu,hq⟩ := geometric_hahn_banach_compact_closed conv compact cvQ clQ disj
  let C (i : ι) : ℝ := f (Pi.single i 1,0,0)
  let A := f (0,1,0)
  let D := f (0,0,1)
  have posu : 0 < u := by simpa using hs 0 origin
  have base : ((0,0,T) : ((ι → ℝ) × ℝ × ℝ)) ∈ Q := by
    change (0 : ι → ℝ) ≤ 0 ∧ (0:ℝ) ∈ ({0}:Set ℝ) ∧ T ≤ T
    exact ⟨le_rfl,rfl,le_rfl⟩
  have obj := hq _ base
  rw [expand f] at obj
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add] at obj
  have posD : 0 < D := by
    have : 0 < T*D := posu.trans (hu.trans obj)
    exact pos_of_mul_pos_right this hT.le
  have posC (i : ι) : 0 ≤ C i := by
    apply affine_slope_nonneg (b := T*D-v)
    intro t ht
    let Y : ((ι → ℝ) × ℝ × ℝ) := (Pi.single i t,0,T)
    have good : Y ∈ Q := by
      change (0:ι→ℝ) ≤ Pi.single i t ∧ (0:ℝ) ∈ ({0}:Set ℝ) ∧ T ≤ T
      refine ⟨?_,rfl,le_rfl⟩
      intro j
      by_cases h : i = j <;> simp [h,ht]
    have sy := hq Y good
    change v < f (Pi.single i t,0,T) at sy
    rw [expand f] at sy
    simp [Pi.single_apply] at sy
    dsimp [C,D]
    linarith
  refine ⟨fun i => C i/D,-A/D,u/D,fun i => div_nonneg (posC i) posD.le,
    (div_lt_iff₀ posD).mpr (hu.trans obj),?_⟩
  rintro ⟨r,k,z⟩ hx
  have h := hs _ hx
  rw [expand f] at h
  change (∑ i, r i*C i) + k*A + z*D < u at h
  change z ≤ u/D+(-A/D)*k-∑ i,(C i/D)*r i
  simp_rw [show ∀ i, (C i/D)*r i = (r i*C i)/D by intro i; ring]
  rw [← Finset.sum_div]
  calc
    z ≤ (u+(-A)*k-∑i,r i*C i)/D := (le_div_iff₀ posD).mpr (by linarith)
    _ = _ := by ring

/-- Compactness restricts the inequalities in an infeasible moment slice to a finite list.
The finite-dimensional separation theorem then gives nonnegative dual multipliers. -/
theorem compact_moment_certificate {ι : Type*} {S : Set (((ι → ℝ) × ℝ × ℝ))} {T : ℝ}
    (compact : IsCompact S) (conv : Convex ℝ S) (origin : 0 ∈ S) (hT : 0 < T)
    (primal : ∀ X ∈ S, (∀ i, 0 ≤ X.1 i) → X.2.1 = 0 → X.2.2 < T) :
    ∃ (J : Finset ι) (c : J → ℝ) (a cost : ℝ), (∀ i, 0 ≤ c i) ∧ cost < T ∧
      ∀ X ∈ S, X.2.2 ≤ cost + a*X.2.1 - ∑ i : J, c i*X.1 i := by
  classical
  let K := S ∩ {x : ((ι → ℝ) × ℝ × ℝ) | x.2.1 = 0 ∧ T ≤ x.2.2}
  have ck : IsCompact K := compact.inter_right ((isClosed_eq (continuous_fst.comp continuous_snd)
      continuous_const).inter (isClosed_le continuous_const (continuous_snd.comp continuous_snd)))
  let U (i : ι) := {x : ((ι → ℝ) × ℝ × ℝ) | x.1 i < 0}
  have op (i : ι) : IsOpen (U i) := isOpen_lt ((continuous_apply i).comp continuous_fst) continuous_const
  have cover : K ⊆ ⋃ i, U i := by
    intro x hx
    by_contra! contra
    have le (i : ι) : 0 ≤ x.1 i := le_of_not_gt (fun bad => contra (mem_iUnion.mpr ⟨i,bad⟩))
    exact (primal x hx.1 le hx.2.1).not_ge hx.2.2
  obtain ⟨J,finiteCover⟩ := ck.elim_finite_subcover U op cover
  let π (x : ((ι → ℝ) × ℝ × ℝ)) : ((J → ℝ) × ℝ × ℝ) := (fun i => x.1 i,x.2)
  have cπ : Continuous π := by
    change Continuous (fun x : ((ι → ℝ) × ℝ × ℝ) => ((fun i : J => x.1 (i:ι)),x.2))
    fun_prop
  have cv : Convex ℝ (π '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y,conv hx hy ha hb hab,rfl⟩
  have slice : ∀ X ∈ π '' S, (∀ i, 0 ≤ X.1 i) → X.2.1 = 0 → X.2.2 < T := by
    rintro _ ⟨x,hx,rfl⟩ nonneg zero
    by_contra! large
    have mem : x ∈ K := ⟨hx,zero,large⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (finiteCover mem)
    obtain ⟨hiJ,bad⟩ := mem_iUnion.mp hi
    exact (nonneg ⟨i,hiJ⟩).not_gt bad
  obtain ⟨c,a,cost,pos,lt,ineq⟩ := finite_moment_separation (compact.image cπ) cv
    (show 0 ∈ π '' S from ⟨0,origin,rfl⟩) hT slice
  exact ⟨J,c,a,cost,pos,lt,fun x hx => ineq (π x) ⟨x,hx,rfl⟩⟩

/-- The unit-distance instance of Davies's thick certificate, from its spectral primal cutoff. -/
theorem thick_certificate_of_primal {ι : Type*} {R : ι → ℝ → ℝ} {K : ℝ → ℝ} {T : ℝ}
    (hb : ∀ i, ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |R i t| ≤ M)
    (hK : ∀ t : ℝ, 0 ≤ t → |K t| ≤ 1) (hT : 0 < T)
    (primal : ∀ X ∈ closure (convexHull ℝ
      {X : (ι → ℝ) × ℝ × ℝ | X = 0 ∨ X = (fun i => R i 0,1,1) ∨
          ∃ t : ℝ, 0 ≤ t ∧ X = (fun i => R i t,K t,0)}),
      (∀ i, 0 ≤ X.1 i) → X.2.1 = 0 → X.2.2 < T) :
    ∃ (J : Finset ι) (c : J → ℝ) (a cost : ℝ), (∀ i, 0 ≤ c i) ∧ cost < T ∧
      1 ≤ cost + a - ∑ i : J, c i * R i 0 ∧
      ∀ t : ℝ, 0 ≤ t → 0 ≤ cost + a * K t - ∑ i : J, c i * R i t := by
  let G := {X : (ι → ℝ) × ℝ × ℝ | X = 0 ∨ X = (fun i => R i 0,1,1) ∨
          ∃ t : ℝ, 0 ≤ t ∧ X = (fun i => R i t,K t,0)}
  let S := closure (convexHull ℝ G)
  have mem : G ⊆ S := (subset_convexHull ℝ _).trans subset_closure
  have cv : Convex ℝ S := (convex_convexHull ℝ G).closure
  have compact : IsCompact S := by
    classical
    choose M bound using hb
    let box : Set (((ι → ℝ) × ℝ × ℝ)) := (univ.pi (fun i => Icc (-M i) (M i))) ×ˢ Icc (-1) 1 ×ˢ Icc 0 1
    have cmp : IsCompact box := (isCompact_univ_pi (fun _ => isCompact_Icc)).prod
      (isCompact_Icc.prod isCompact_Icc)
    have cv : Convex ℝ box := (convex_pi (fun _ _ => convex_Icc _ _)).prod
      ((convex_Icc _ _).prod (convex_Icc _ _))
    apply cmp.closure_of_subset
    apply convexHull_min _ cv
    intro X hX
    rcases hX with rfl | rfl | ⟨t,ht,rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i _
        have h := (abs_nonneg _).trans (bound i 0 le_rfl)
        exact ⟨neg_nonpos.mpr h,h⟩
      · change (-1:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1
        norm_num
      · change (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1
        norm_num
    · refine ⟨fun i _ => abs_le.mp (bound i 0 le_rfl), ?_, ?_⟩ <;> norm_num
    · exact ⟨fun i _ => abs_le.mp (bound i t ht), abs_le.mp (hK t ht), by norm_num⟩
  obtain ⟨J,c,a,cost,hc,hcost,bound⟩ := compact_moment_certificate compact cv
    (mem (Or.inl rfl)) hT primal
  refine ⟨J,c,a,cost,hc,hcost,?_,fun t ht => ?_⟩
  · simpa only [mul_one] using bound _ (mem (Or.inr (Or.inl rfl)))
  · exact bound _ (mem (Or.inr (Or.inr ⟨t,ht,rfl⟩)))

end Davies704.PublicDuality
end

section
open MeasureTheory Set Filter
open scoped Topology Interval

namespace Davies704.PublicKernel

/- Integration by parts gives inverse-frequency decay for a continuously differentiable
   weight vanishing at the two endpoints. -/
private theorem cosine_integral_decay {w D : ℝ → ℝ} (cw : Continuous w) (cD : Continuous D)
    (dw : ∀ u, HasDerivAt w (D u) u) (left : w (-1) = 0) (right : w 1 = 0) :
    Tendsto (fun s : ℝ => ∫ u in (-1:ℝ)..1, Real.cos (s*u)*w u) atTop (𝓝 0) := by
  let C : ℝ := ∫ u in (-1:ℝ)..1, |D u|
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (show Tendsto (fun s : ℝ => C/s) atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  let f (u : ℝ) := Real.cos (s*u)*w u
  let g (u : ℝ) := Real.sin (s*u)*D u
  have cf : Continuous f := (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul cw
  have cg : Continuous g := (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul cD
  have d (u : ℝ) (_ : u ∈ uIcc (-1:ℝ) 1) :
      HasDerivAt (fun x => Real.sin (s*x)*w x) (s*f u + g u) u := by
    have h := ((Real.hasDerivAt_sin (s*u)).comp u ((hasDerivAt_id u).const_mul s)).mul (dw u)
    apply h.congr_deriv
    dsimp [f, g]
    ring
  have intf : IntervalIntegrable (fun x => s*f x) volume (-1) 1 := (continuous_const.mul cf).intervalIntegrable _ _
  have intg : IntervalIntegrable g volume (-1) 1 := cg.intervalIntegrable _ _
  have ibp := intervalIntegral.integral_eq_sub_of_hasDerivAt d (intf.add intg)
  simp only [intervalIntegral.integral_add intf intg, intervalIntegral.integral_const_mul,
    left, right, mul_zero, sub_zero] at ibp
  have eq : s * (∫ u in (-1:ℝ)..1, f u) = -(∫ u in (-1:ℝ)..1, g u) := by linarith
  have bound : |∫ u in (-1:ℝ)..1, g u| ≤ C := by
    apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1:ℝ) ≤ 1)).trans
    apply intervalIntegral.integral_mono_on (by norm_num) (cg.abs.intervalIntegrable _ _) (cD.abs.intervalIntegrable _ _)
    intro u _
    simpa only [g, abs_mul, one_mul] using
      mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (s*u)) (abs_nonneg (D u))
  have eb := congrArg abs eq
  rw [abs_mul, abs_of_pos hs, abs_neg] at eb
  rw [Real.norm_eq_abs, le_div_iff₀ hs, mul_comm]
  exact eb.le.trans bound


/-- The spherical cosine integral in the physical Fourier frequency of the finite-point reduction. -/
theorem integral_properties {d : ℕ} (hd : 5 ≤ d) :
    let K : ℝ → ℝ := fun t =>
      (∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
        (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2))
    Continuous K ∧ Tendsto K atTop (𝓝 0) ∧ (∀ t, |K t| ≤ 1) ∧ K 0 = 1 := by
  let q : ℝ := ((d:ℝ)-3)/2
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 1 ≤ q := by dsimp [q]; linarith
  let w (u : ℝ) := (1-u^2)^q
  let m : ℝ := ∫ u in (-1:ℝ)..1, w u
  let H (s : ℝ) := (∫ u in (-1:ℝ)..1, Real.cos (s*u)*w u)/m
  have cw : Continuous w := (Real.continuous_rpow_const (by linarith : 0 ≤ q)).comp
    (show Continuous (fun u : ℝ => 1-u^2) by fun_prop)
  have mass : 0 < m := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (cw.intervalIntegrable _ _)
    · intro u hu
      apply Real.rpow_pos_of_pos
      nlinarith only [mul_pos (sub_pos.mpr hu.2) (show 0 < 1+u by linarith [hu.1])]
    · norm_num
  let D (u : ℝ) := (-2*u)*q*(1-u^2)^(q-1)
  have powcont : Continuous (fun u : ℝ => (1-u^2)^(q-1)) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ q-1)).comp
      (show Continuous (fun u : ℝ => 1-u^2) by fun_prop)
  have cD : Continuous D := (show Continuous (fun u : ℝ => (-2*u)*q) by fun_prop).mul powcont
  have dw (u : ℝ) : HasDerivAt w (D u) u := by
    have h := (((hasDerivAt_id u).pow 2).const_sub 1).rpow_const (p := q) (Or.inr hq)
    apply h.congr_deriv
    dsimp [D]
    ring
  have ne : q ≠ 0 := by linarith
  have left : w (-1) = 0 := by change (1-(-1:ℝ)^2)^q=0; norm_num [Real.zero_rpow ne]
  have right : w 1 = 0 := by change (1-(1:ℝ)^2)^q=0; norm_num [Real.zero_rpow ne]
  have decay : Tendsto H atTop (𝓝 0) := by
    simpa only [H,zero_div] using (cosine_integral_decay cw cD dw left right).div_const m
  have ch : Continuous H := by
    have cf : Continuous (Function.uncurry (fun s u : ℝ => Real.cos (s*u)*w u)) :=
      (Real.continuous_cos.comp (continuous_fst.mul continuous_snd)).mul (cw.comp continuous_snd)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cf (-1) 1).div_const _
  refine ⟨ch.comp (continuous_const.mul continuous_id),
    decay.comp ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < 2*Real.pi)).mpr tendsto_id),?_,?_⟩
  · intro t
    let f (u : ℝ) := Real.cos (2*Real.pi*t*u)*w u
    have cf : Continuous f := (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul cw
    change |(∫ u in (-1:ℝ)..1, f u)/m| ≤ 1
    rw [abs_div,abs_of_pos mass,div_le_one mass]
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1:ℝ) ≤ 1)).trans ?_
    apply intervalIntegral.integral_mono_on (by norm_num) (cf.abs.intervalIntegrable _ _) (cw.intervalIntegrable _ _)
    intro u hu
    have base : 0 ≤ 1-u^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ 1+u by linarith [hu.1])]
    have nonneg : 0 ≤ w u := Real.rpow_nonneg base _
    change |Real.cos (2*Real.pi*t*u)*w u| ≤ w u
    rw [abs_mul,abs_of_nonneg nonneg]
    exact mul_le_of_le_one_left nonneg (Real.abs_cos_le_one _)
  · change (∫u in (-1:ℝ)..1, Real.cos (2*Real.pi*0*u)*w u)/m = 1
    simp only [mul_zero,zero_mul,Real.cos_zero,one_mul]
    exact div_self mass.ne'

end Davies704.PublicKernel
end

section
open scoped BigOperators

namespace Davies704.FiniteLattice

/-- Squared coordinate differences scale by the square of a common scalar. -/
theorem integral_dist {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    {u v : Fin d → ℤ} {m : ℕ}
    (hu : ∀ i, (u i : ℝ) = (m : ℝ) * x i)
    (hv : ∀ i, (v i : ℝ) = (m : ℝ) * y i) :
    Real.sqrt (∑ i, ((v i - u i : ℤ) : ℝ)^2) = (m : ℝ) * dist x y := by
  have squares : (∑ i, ((v i - u i : ℤ) : ℝ)^2) = ((m : ℝ)*dist x y)^2 := by
    rw [mul_pow, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_sub, hu, hv]
    change ((m : ℝ)*y i-m*x i)^2 = (m:ℝ)^2*(x i-y i)^2
    ring
  rw [squares, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)]

/-- A single strictly positive denominator clears an arbitrary finite family of
rational-coordinate Euclidean sites and preserves all distances up to its scale. -/
theorem integralize_sites {I : Type*} [Fintype I] {d : ℕ}
    (x : I → EuclideanSpace ℝ (Fin d)) (rat : ∀ j i, ∃ r : ℚ, (r : ℝ) = x j i) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : I → Fin d → ℤ,
      (∀ j i, (z j i : ℝ) = (m : ℝ) * x j i) ∧
      (∀ a b, z a = z b ↔ x a = x b) ∧
      (∀ a b, Real.sqrt (∑ i, ((z b i-z a i : ℤ):ℝ)^2) = (m:ℝ)*dist (x a) (x b)) := by
  classical
  choose r hr using rat
  let m := ∏ a : I × Fin d, (r a.1 a.2).den
  have hm : 0 < m := Finset.prod_pos (fun a _ => (r a.1 a.2).den_pos)
  have dvd (j : I) (i : Fin d) : (r j i).den ∣ m :=
    Finset.dvd_prod_of_mem (fun a : I × Fin d => (r a.1 a.2).den)
      (Finset.mem_univ (j,i))
  choose k hk using dvd
  let z (j : I) (i : Fin d) : ℤ := (r j i).num * (k j i : ℤ)
  have scale (j : I) (i : Fin d) : (z j i : ℝ) = (m : ℝ) * x j i := by
    rw [← hr, hk j i, Rat.cast_def]
    dsimp [z]
    push_cast
    have hn : ((r j i).den : ℝ) ≠ 0 := by exact_mod_cast (r j i).den_ne_zero
    field_simp
  refine ⟨m, hm, z, scale, ?_, fun a b => integral_dist (scale a) (scale b)⟩
  intro a b
  constructor
  · intro h
    ext i
    exact mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)
      ((scale a i).symm.trans ((congrArg (fun f : Fin d → ℤ => (f i : ℝ)) h).trans (scale b i)))
  · intro h
    funext i
    exact_mod_cast (show (z a i : ℝ) = (z b i : ℝ) by rw [scale, scale, h])

/-- Reindex an arbitrary finite family of Boolean-copositive matrices onto
finite images in a common type. No disjointness between images is needed. -/
theorem transport_matrices {Q Y : Type*} [DecidableEq Y]
    {I : Q → Type*} [∀ q, Fintype (I q)] (f : ∀ q, I q ↪ Y)
    (W : ∀ q, I q → I q → ℝ)
    (cp : ∀ q (S : Finset (I q)), 0 ≤ ∑ i ∈ S, ∑ j ∈ S, W q i j) :
    ∃ (U : Q → Finset Y) (Z : Q → Y → Y → ℝ),
      (∀ q (S : Finset Y), S ⊆ U q → 0 ≤ ∑ u ∈ S, ∑ v ∈ S, Z q u v) ∧
      ∀ q (K : Y → Y → ℝ),
        (∑ u ∈ U q, ∑ v ∈ U q, Z q u v * K u v) =
          ∑ i, ∑ j, W q i j * K (f q i) (f q j) := by
  classical
  let U (q : Q) := Finset.univ.map (f q)
  let Z (q : Q) (x y : Y) := Function.extend (f q)
    (fun i => Function.extend (f q) (W q i) (fun _ => 0) y) (fun _ => 0) x
  have onSite (q : Q) (i j : I q) : Z q (f q i) (f q j) = W q i j := by
    simp only [Z,(f q).injective.extend_apply]
  refine ⟨U,Z,?_,?_⟩
  · intro q S subset
    let T : Finset (I q) := Finset.univ.filter (fun i => f q i ∈ S)
    have exactImage : T.map (f q) = S := by
      ext x
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
        exact (Finset.mem_filter.mp hi).2
      · intro hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (subset hx)
        exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
    rw [← exactImage]
    simpa only [Finset.sum_map,Function.comp_apply,onSite] using cp q T
  · intro q K
    simp only [U,Finset.sum_map,onSite]

/-- Split all diagonal pairs from the sum, with the same `erase` convention
as the integer-lattice target. -/
theorem split_diagonal {Q Y : Type*} [Fintype Q] [DecidableEq Y] (U : Q → Finset Y)
    (Z : Q → Y → Y → ℝ) (K : Y → Y → ℝ) (diag : ∀ y, K y y = 1) :
    (∑ q, ∑ x ∈ U q, ∑ y ∈ U q, Z q x y * K x y) =
      (∑ q, ∑ x ∈ U q, Z q x x) +
      ∑ q, ∑ x ∈ U q, ∑ y ∈ (U q).erase x, Z q x y * K x y := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  simpa only [diag,mul_one] using
    (Finset.add_sum_erase (U q) (fun y => Z q x y * K x y) hx).symm

/-- Clear all rational coordinates of all blocks with one denominator, then
evaluate the given radial inequality at the scaled frequency. -/
theorem integer_certificate_of_rational {d ℓ : ℕ}
    (A : Fin ℓ → Finset (EuclideanSpace ℝ (Fin d)))
    (rational : ∀ q, (↑(A q) : Set (EuclideanSpace ℝ (Fin d))) ⊆ Set.range (fun r : Fin d → ℚ => (WithLp.toLp 2 (fun i => (r i : ℝ)) : EuclideanSpace ℝ (Fin d))))
    (W : ∀ q, Matrix (A q) (A q) ℝ) (cp : ∀ q (S : Finset (A q)), 0 ≤ ∑ i ∈ S, ∑ j ∈ S, W q i j)
    (K : ℝ → ℝ) (K0 : K 0 = 1) (z₀ a bound : ℝ) (value : z₀ < bound)
    (mass : 1 ≤ z₀ + a - ∑ q, ∑ i, ∑ j, W q i j)
    (radial : ∀ t : ℝ, 0 ≤ t → 0 ≤ z₀ + a * K t -
      ∑ q, ∑ i, ∑ j, W q i j * K (dist (i : EuclideanSpace ℝ (Fin d)) j * t)) :
    ∃ (m ℓ : ℕ) (U : Fin ℓ → Finset (Fin d → ℤ))
      (Z : Fin ℓ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (z₀ a : ℝ),
      0 < m ∧ z₀ < bound ∧
      (∀ q (S : Finset (Fin d → ℤ)), S ⊆ U q → 0 ≤ ∑ u ∈ S, ∑ v ∈ S, Z q u v) ∧
      1 ≤ z₀ + a - ∑ q, ∑ u ∈ U q, ∑ v ∈ U q, Z q u v ∧
      ∀ τ : ℝ, 0 ≤ τ →
        0 ≤ z₀ - ∑ q, ∑ u ∈ U q, Z q u u + a * K ((m : ℝ)*τ) -
          ∑ q, ∑ u ∈ U q, ∑ v ∈ (U q).erase u,
            Z q u v * K (Real.sqrt (∑ i : Fin d, ((v i-u i : ℤ):ℝ)^2) * τ) := by
  classical
  let x (i : Σ q, A q) : EuclideanSpace ℝ (Fin d) := i.2.val
  have coords (j : Σ q, A q) (i : Fin d) : ∃ r : ℚ, (r:ℝ) = x j i := by
    obtain ⟨r,hr⟩ := rational j.1 j.2.property
    exact ⟨r i, congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) hr⟩
  obtain ⟨m,hm,z,_,eqSite,distSite⟩ := integralize_sites x coords
  let f (q : Fin ℓ) : A q ↪ (Fin d → ℤ) :=
    ⟨fun i => z ⟨q,i⟩, fun i j h => Subtype.ext ((eqSite ⟨q,i⟩ ⟨q,j⟩).mp h)⟩
  obtain ⟨U,Z,Zcp,push⟩ := transport_matrices f W cp
  have total (q : Fin ℓ) : (∑ u ∈ U q, ∑ v ∈ U q, Z q u v) = ∑ i, ∑ j, W q i j := by
    simpa only [mul_one] using push q (fun _ _ => 1)
  refine ⟨m,ℓ,U,Z,z₀,a,hm,value,Zcp,?_,?_⟩
  · simpa only [total] using mass
  · intro τ hτ
    let L (u v : Fin d → ℤ) := K (Real.sqrt (∑ i, ((v i-u i : ℤ):ℝ)^2)*τ)
    have diag (u : Fin d → ℤ) : L u u = 1 := by simpa [L] using K0
    have equalPair (q : Fin ℓ) (i j : A q) : L (f q i) (f q j) =
        K (dist (i : EuclideanSpace ℝ (Fin d)) j * ((m:ℝ)*τ)) := by
      unfold L
      have h := distSite ⟨q,i⟩ ⟨q,j⟩
      change K (_ * τ) = K _
      rw [show Real.sqrt (∑ h, (((f q j) h - (f q i) h : ℤ):ℝ)^2) =
          (m:ℝ)*dist (i : EuclideanSpace ℝ (Fin d)) j from h]
      ring_nf
    have all : (∑ q, ∑ u ∈ U q, ∑ v ∈ U q, Z q u v * L u v) =
        ∑ q, ∑ i, ∑ j, W q i j * K (dist (i : EuclideanSpace ℝ (Fin d)) j * ((m:ℝ)*τ)) := by
      apply Finset.sum_congr rfl
      intro q _
      simpa only [equalPair] using push q L
    have nonneg := radial ((m:ℝ)*τ) (mul_nonneg (Nat.cast_nonneg _) hτ)
    rw [← all,split_diagonal U Z L diag] at nonneg
    change 0 ≤ z₀ - _ + a * K ((m:ℝ)*τ) - ∑ q, ∑ u ∈ U q, ∑ v ∈ (U q).erase u, Z q u v * L u v
    linarith only [nonneg]

end Davies704.FiniteLattice
end

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H2_R1

/-- Davies, Theorem 8.1. A polynomial lower bound yields an upper bound for
the density of measurable unit-distance-avoiding sets in Euclidean space. -/
def H1 : Prop :=
  ∀ d : ℕ, 5 ≤ d →
  let K : ℝ → ℝ := fun t =>
    (∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2))
  let m := sSup {δ : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A ∧
    (∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) ∧
    limsup (fun n : ℕ => volume.real (A ∩ {x | ∀ i, |x i| ≤ (n:ℝ)})/(2*(n:ℝ))^d) atTop = δ}
  ∀ (P : Polynomial ℝ) (B : ℝ), P.eval 0 = 1 → 0 < B →
    (∀ s : ℝ, 0 ≤ s → -B ≤ P.eval (s^2)*K (s/(2*Real.pi))) → m ≤ B/(1+B)

/-- The feasible-primal bound in the DeCorte–de Oliveira Filho–Vallentin
characterization. The last coordinate records the marked zero-frequency mass. -/
def H2 : Prop :=
  ∀ d : ℕ, 5 ≤ d →
  let K : ℝ → ℝ := fun t =>
    (∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2))
  let m := sSup {δ : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A ∧
    (∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) ∧
    limsup (fun n : ℕ => volume.real (A ∩ {x | ∀ i, |x i| ≤ (n:ℝ)})/(2*(n:ℝ))^d) atTop = δ}
  let I := {R : ℝ → ℝ // ∃ (n : ℕ) (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (Z : Matrix (Fin n) (Fin n) ℝ), (∀ u, IsFiniteMeasure (μ u)) ∧
    (∀ u, NullSingletonClass (μ u)) ∧
    (∀ w : Fin n → ℝ, (∀ u, 0 ≤ w u) → 0 ≤ ∑ u, ∑ v, Z u v*w u*w v) ∧
    ∀ t, R t = ∑ u, ∑ v, Z u v * ∫ z, K (dist z.1 z.2*t) ∂(μ u).prod (μ v)}
  let G := {x : (I → ℝ) × ℝ × ℝ | x = 0 ∨ x = (fun F : I => F.val 0,1,1) ∨
    ∃ t : ℝ, 0 ≤ t ∧ x = (fun F : I => F.val t,K t,0)}
  ∀ x ∈ closure (convexHull ℝ G), (∀ F, 0 ≤ x.1 F) → x.2.1 = 0 → x.2.2 ≤ m

theorem main : H1 → H2 → OMA.R_Erdos704_erdos_704_variants_davies_lower_R1.H2 := by
  intro poly primal d hd
  classical
  dsimp only
  intro P B p0 hB envelope ε hε
  let K : ℝ → ℝ := fun t =>
    (∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2))
  let I := {R : ℝ → ℝ // ∃ (n : ℕ) (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (Z : Matrix (Fin n) (Fin n) ℝ), (∀ u, IsFiniteMeasure (μ u)) ∧
    (∀ u, NullSingletonClass (μ u)) ∧
    (∀ w : Fin n → ℝ, (∀ u, 0 ≤ w u) → 0 ≤ ∑ u, ∑ v, Z u v*w u*w v) ∧
    ∀ t, R t = ∑ u, ∑ v, Z u v * ∫ z, K (dist z.1 z.2*t) ∂(μ u).prod (μ v)}
  let T := B/(1+B)+ε/2
  have hT : 0 < T := add_pos (div_pos hB (by linarith)) (half_pos hε)
  obtain ⟨cont,decay,bound,hK⟩ := Davies704.PublicKernel.integral_properties hd
  have hb (F : I) : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |F.val t| ≤ M := by
    obtain ⟨n,μ,Z,hf,_,_,repr⟩ := F.property
    let : ∀ u, IsFiniteMeasure (μ u) := hf
    obtain ⟨M,est⟩ := Davies704.PublicExtraction.thick_bound μ Z (K := K) bound
    exact ⟨M,fun t ht => by rw [repr t]; exact est t ht⟩
  have cutoff := poly d hd P B p0 hB envelope
  obtain ⟨J,c,a,cost,hc,hcost,norm,rad⟩ := Davies704.PublicDuality.thick_certificate_of_primal
    (R := fun F : I => F.val) (K := K) hb (fun t _ => bound t) hT
    (fun x hx cop zero => lt_of_le_of_lt ((primal d hd x hx cop zero).trans cutoff)
      (lt_add_of_pos_right _ (half_pos hε)))
  let l := Fintype.card J
  let e := (Fintype.equivFin J).symm
  let η := (ε/2)/((l:ℝ)+1)
  have hd' : 0 < (l:ℝ)+1 := by positivity
  have hη : 0 < η := div_pos (half_pos hε) hd'
  have pick (q : Fin l) : ∃ (A : Finset (EuclideanSpace ℝ (Fin d))) (W : Matrix A A ℝ),
      (↑A : Set _) ⊆ range (fun r : Fin d → ℚ => (WithLp.toLp 2 (fun i => (r i : ℝ)) : EuclideanSpace ℝ (Fin d))) ∧
      (∀ S : Finset A, 0 ≤ ∑ u ∈ S, ∑ v ∈ S, W u v) ∧
      (∑ u, ∑ v, W u v) = c (e q)*(e q).val.val 0 ∧
      ∀ t : ℝ, 0 ≤ t → |(∑ u, ∑ v, W u v*K (dist (u : EuclideanSpace ℝ (Fin d)) v*t)) -
        c (e q)*(e q).val.val t| < η := by
    let F : I := (e q).val
    obtain ⟨n,μ,Z,hf,ha,cp,repr⟩ := F.property
    let : ∀ u, IsFiniteMeasure (μ u) := hf
    let : ∀ u, NullSingletonClass (μ u) := ha
    exact Davies704.PublicExtraction.rational_approximation μ Z cp cont decay bound hK repr (hc (e q)) hη
  choose A W sites cone total uniform using pick
  have sum (t : ℝ) : (∑ j : Fin l, c (e j)*(e j).val.val t) = ∑ i : J, c i*i.val.val t :=
    e.sum_comp (fun i : J => c i*i.val.val t)
  apply Davies704.FiniteLattice.integer_certificate_of_rational A sites W cone K hK
    (cost+ε/2) a (B/(1+B)+ε) (by dsimp [T] at hcost; linarith)
  · simp_rw [total]
    rw [sum]
    linarith
  · intro t ht
    let V (j : Fin l) := ∑ x, ∑ y, W j x y*K (dist (x : EuclideanSpace ℝ (Fin d)) y*t)
    have step (j : Fin l) : V j-c (e j)*(e j).val.val t ≤ η :=
      (le_abs_self _).trans (uniform j t ht).le
    have err := Finset.sum_le_sum (s := Finset.univ) (fun j _ => step j)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,sum] at err
    have small : (l:ℝ)*η ≤ ε/2 := by
      change (l:ℝ)*((ε/2)/((l:ℝ)+1)) ≤ ε/2
      rw [← mul_div_assoc,div_le_iff₀ hd']
      linarith
    change 0 ≤ cost+ε/2+a*K t-∑ j, V j
    linarith [rad t ht]

end OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H2_R1
