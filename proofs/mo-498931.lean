import OMAStatements.S_mo_498931

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal Topology

namespace OMA.S_mo_498931

private lemma ae_bound {μ : Measure ℝ} (f : Lp ℝ ∞ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  simpa [Lp.norm_def, ← toReal_eLpNorm (Lp.aestronglyMeasurable f)] using
    ae_le_lpNorm_exponent_top (Lp.memLp f)

private lemma norm_bound {μ : Measure ℝ} [IsFiniteMeasure μ] (f : Lp ℝ ∞ μ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  simpa using Lp.norm_le_of_ae_bound hC h

section Kernel
variable {β : Measure ℝ} [IsProbabilityMeasure β] {K : Kernel ℝ ℝ} [IsMarkovKernel K]
variable (T : Lp ℝ ∞ (K ∘ₘ β) →L[ℝ] Lp ℝ ∞ β)
variable (hT : ∀ f : Lp ℝ ∞ (K ∘ₘ β), ⇑(T f) =ᵐ[β] fun y => ∫ x, f x ∂K y)

include hT

private lemma contraction (f : Lp ℝ ∞ (K ∘ₘ β)) : ‖T f‖ ≤ ‖f‖ := by
  apply norm_bound _ (norm_nonneg _)
  filter_upwards [hT f, Measure.ae_ae_of_ae_comp (ae_bound f)] with y hy hb
  rw [hy]
  simpa using norm_integral_le_of_norm_le_const hb

private lemma test_indicator {A : Set ℝ} (hA : MeasurableSet A) :
    let f := indicatorConstLp ∞ hA (measure_ne_top (K ∘ₘ β) A) (1 : ℝ)
    ⇑(T f) =ᵐ[β] fun y => (K y).real A := by
  intro f
  have hf : ⇑f =ᵐ[K ∘ₘ β] A.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  filter_upwards [hT f, Measure.ae_ae_of_ae_comp hf] with y hy h
  rw [hy, integral_congr_ae h]
  exact integral_indicator_one hA

private lemma concentration_of_isometry
    (hi : ∀ f, ‖T f‖ = ‖f‖) (A : Set ℝ) (hA : MeasurableSet A) (hp : 0 < (K ∘ₘ β) A) :
    essSup (fun y => K y A) β = 1 := by
  let f := indicatorConstLp ∞ hA (measure_ne_top (K ∘ₘ β) A) (1 : ℝ)
  let c := essSup (fun y => K y A) β
  have hc : c ≤ 1 := essSup_le_of_ae_le _ (.of_forall fun y => prob_le_one)
  have he : ‖T f‖ = 1 := by rw [hi]; simp [f, norm_indicatorConstLp_top hp.ne']
  have hb : ‖T f‖ ≤ c.toReal := by
    apply norm_bound _ ENNReal.toReal_nonneg
    filter_upwards [test_indicator T hT hA, ENNReal.ae_le_essSup (μ := β) (fun y => K y A)]
      with y hy h
    change ‖T f y‖ ≤ _
    rw [hy, Real.norm_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hc) h
  apply le_antisymm hc
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hc)]
  simpa [he] using hb

private lemma upper_level_null
    (hc : ∀ A : Set ℝ, MeasurableSet A → 0 < (K ∘ₘ β) A → essSup (fun y => K y A) β = 1)
    (f : Lp ℝ ∞ (K ∘ₘ β)) {t : ℝ} (ht : ‖T f‖ < t) : (K ∘ₘ β) {x | t < f x} = 0 := by
  let A := {x | t < f x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable
  by_contra hn
  have hsup := hc A hA (pos_iff_ne_zero.mpr hn)
  let M := ‖f‖
  have hM : 0 ≤ M := norm_nonneg _
  have hden : 0 < t + M := by linarith [norm_nonneg (T f)]
  have hb : ∀ᵐ y ∂β, (K y).real A ≤ (‖T f‖ + M) / (t + M) := by
    filter_upwards [hT f, ae_bound (T f), Measure.ae_ae_of_ae_comp (ae_bound f)] with y hy hTy hf
    have hfi : Integrable (⇑f) (K y) :=
      (integrable_const M).mono' (Lp.stronglyMeasurable f).aestronglyMeasurable hf
    have hle : ∀ᵐ x ∂K y, A.indicator (fun _ => t + M) x ≤ f x + M := by
      filter_upwards [hf] with x hx
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA]
        linarith [show t < f x from hxA]
      · rw [indicator_of_notMem hxA]
        have := (abs_le.mp hx).1
        dsimp [M] at *
        linarith
    have hint := integral_mono_ae ((integrable_const _).indicator hA)
      (hfi.add (integrable_const M)) hle
    simp only [Pi.add_apply] at hint
    rw [integral_indicator_const _ hA, integral_add hfi (integrable_const M)] at hint
    simp [smul_eq_mul] at hint
    apply (le_div_iff₀ hden).2
    have := (abs_le.mp hTy).2
    linarith
  have hle : essSup (fun y => K y A) β ≤ ENNReal.ofReal ((‖T f‖ + M) / (t + M)) := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hb] with y hy
    simpa [measureReal_def] using ENNReal.ofReal_le_ofReal hy
  rw [hsup] at hle
  have hlt : (‖T f‖ + M) / (t + M) < 1 := (div_lt_one hden).2 (by linarith)
  exact (not_lt_of_ge hle) (ENNReal.ofReal_lt_one.mpr hlt)

private lemma isometry_of_concentration
    (hc : ∀ A : Set ℝ, MeasurableSet A → 0 < (K ∘ₘ β) A → essSup (fun y => K y A) β = 1)
    (f : Lp ℝ ∞ (K ∘ₘ β)) : ‖T f‖ = ‖f‖ := by
  apply le_antisymm (contraction T hT f)
  apply le_of_forall_gt
  intro u hu
  obtain ⟨t, ht, htu⟩ := exists_between hu
  apply lt_of_le_of_lt _ htu
  have hp := upper_level_null T hT hc f ht
  have hn := upper_level_null T hT hc (-f) (by simpa using ht : ‖T (-f)‖ < t)
  apply norm_bound _ (le_trans (norm_nonneg _) ht.le)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hp, measure_eq_zero_iff_ae_notMem.mp hn,
    Lp.coeFn_neg f] with x hx hx' he
  change ¬ t < f x at hx
  change ¬ t < (-f) x at hx'
  change (-f) x = -f x at he
  exact abs_le.mpr ⟨by linarith, le_of_not_gt hx⟩

end Kernel

section Duality
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private noncomputable def pairing (f : Lp ℝ ∞ μ) : StrongDual ℝ (Lp ℝ 1 μ) :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 f

private lemma pairing_apply (f : Lp ℝ ∞ μ) (g : Lp ℝ 1 μ) :
    pairing f g = ∫ x, f x * g x ∂μ :=
  ContinuousLinearMap.lpPairing_eq_integral _ _ _

private lemma mul_indicator_integral {s : Set ℝ} (hs : MeasurableSet s) (c : ℝ)
    (g : ℝ → ℝ) {p : ℝ≥0∞} :
    (∫ x, g x * indicatorConstLp p hs (measure_ne_top μ s) c x ∂μ) =
      c * ∫ x in s, g x ∂μ := by
  rw [← integral_const_mul, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := measure_ne_top μ s)
    (c := c)] with x hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h, mul_comm]

private lemma bound_of_set_integrals (u : ℝ → ℝ) (hu : Integrable u μ) (C : ℝ)
    (h : ∀ s : Set ℝ, MeasurableSet s → |∫ x in s, u x ∂μ| ≤ C * μ.real s) :
    ∀ᵐ x ∂μ, ‖u x‖ ≤ C := by
  have h₁ : u ≤ᵐ[μ] fun _ => C := by
    apply ae_le_of_forall_setIntegral_le hu (integrable_const C)
    intro s hs _
    simpa [mul_comm] using (abs_le.mp (h s hs)).2
  have h₂ : (fun _ => -C) ≤ᵐ[μ] u := by
    apply ae_le_of_forall_setIntegral_le (integrable_const _) hu
    intro s hs _
    simpa [mul_comm] using (abs_le.mp (h s hs)).1
  filter_upwards [h₁, h₂] with x hx hy using abs_le.mpr ⟨hy,hx⟩

private lemma pairing_norm (f : Lp ℝ ∞ μ) : ‖pairing f‖ = ‖f‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro g
    rw [pairing_apply, L1.norm_eq_integral_norm g, ← integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae
    · exact ((ContinuousLinearMap.mul ℝ ℝ).integrable_of_bilin_of_bdd_left ‖f‖
        (Lp.aestronglyMeasurable f) (ae_bound f) (memLp_one_iff_integrable.mp (Lp.memLp g))).norm
    · exact ((memLp_one_iff_integrable.mp (Lp.memLp g)).norm.const_mul _)
    filter_upwards [ae_bound f] with x hx
    rw [norm_mul]
    gcongr
  · apply norm_bound _ (norm_nonneg _)
    apply bound_of_set_integrals _ ((Lp.memLp f).integrable le_top)
    intro s hs
    have h := (pairing f).le_opNorm (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ))
    simpa [pairing_apply, mul_indicator_integral hs, norm_indicatorConstLp one_ne_zero
      ENNReal.one_ne_top, Real.norm_eq_abs] using h

/-- Restrict an L¹ functional to L² and use its Riesz representative. Testing it on
indicators bounds the representative almost everywhere by the original operator norm. -/
private lemma exists_density (F : StrongDual ℝ (Lp ℝ 1 μ)) :
    ∃ f : Lp ℝ ∞ μ, pairing f = F := by
  let oneFun := (memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp _
  let J := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1 oneFun
  have hJ (g : Lp ℝ 2 μ) : ⇑(J g) =ᵐ[μ] ⇑g := by
    have h := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) oneFun g
    filter_upwards [h, (memLp_const (μ := μ) (p := 2) (1 : ℝ)).coeFn_toLp] with x hx hx'
    change J g x = _
    exact hx.trans (by change oneFun x * g x = g x; change oneFun x = 1 at hx'; rw [hx', one_mul])
  let v := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (F.comp J)
  have hrep (g : Lp ℝ 2 μ) : F (J g) = ∫ x, v x * g x ∂μ := by
    change (F.comp J) g = _
    rw [← InnerProductSpace.toDual_symm_apply, L2.inner_def]
    simp [v, RCLike.inner_apply, mul_comm]
  have hset (s : Set ℝ) (hs : MeasurableSet s) (c : ℝ) :
      F (indicatorConstLp 1 hs (measure_ne_top μ s) c) = c * ∫ x in s, v x ∂μ := by
    let g := indicatorConstLp 2 hs (measure_ne_top μ s) c
    have hj : J g = indicatorConstLp 1 hs (measure_ne_top μ s) c :=
      Lp.ext ((hJ g).trans (indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm))
    rw [← hj, hrep]
    exact mul_indicator_integral hs c v
  have hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ ‖F‖ := by
    apply bound_of_set_integrals _ ((Lp.memLp v).integrable (by norm_num))
    intro s hs
    have h := F.le_opNorm (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ))
    simpa [hset, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, Real.norm_eq_abs] using h
  let hm := memLp_top_of_bound (Lp.aestronglyMeasurable v) ‖F‖ hv
  let f := hm.toLp _
  refine ⟨f, ContinuousLinearMap.ext fun g => ?_⟩
  induction g using Lp.induction (hp_ne_top := ENNReal.one_ne_top) with
  | @indicatorConst c s hs hμs =>
    rw [Lp.simpleFunc.coe_indicatorConst, hset, pairing_apply, mul_indicator_integral]
    exact congrArg (c * ·) (integral_congr_ae (ae_restrict_of_ae hm.coeFn_toLp))
  | add _ _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | isClosed => exact isClosed_eq (pairing f).continuous F.continuous

end Duality

section Balls

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : E →L[ℝ] F)

private lemma closure_of_dual_isometry
    (h : ∀ φ : StrongDual ℝ F, ‖φ.comp S‖ = ‖φ‖) :
    closedBall (0 : F) 1 ⊆ closure (S '' ball 0 1) := by
  intro y hy
  by_contra hn
  obtain ⟨φ, t, hsep, hlt⟩ := geometric_hahn_banach_closed_point
    ((convex_ball (0 : E) 1).linear_image S.toLinearMap).closure isClosed_closure hn
  have hnorm : t < ‖φ.comp S‖ := by
    rw [h]
    exact hlt.trans_le ((le_abs_self _).trans (φ.unit_le_opNorm y (mem_closedBall_zero_iff.mp hy)))
  obtain ⟨x, hx, hφ⟩ := (φ.comp S).exists_lt_apply_of_lt_opNorm hnorm
  have pos := hsep (S x) (subset_closure (mem_image_of_mem S (mem_ball_zero_iff.mpr hx)))
  have neg := hsep (S (-x)) (subset_closure (mem_image_of_mem S (mem_ball_zero_iff.mpr
    (by simpa using hx))))
  simp only [map_neg] at neg
  exact (not_lt_of_ge (abs_le.mpr ⟨by linarith, pos.le⟩ : |φ (S x)| ≤ t)) hφ

private lemma approximate_preimage
    (h : closedBall (0 : F) 1 ⊆ closure (S '' ball 0 1)) (q : ℝ) (hq : 0 < q) (v : F) :
    ∃ x : E, ‖x‖ ≤ ‖v‖ ∧ ‖v - S x‖ ≤ q * ‖v‖ := by
  by_cases hv : v = 0
  · subst v
    exact ⟨0, by simp, by simp⟩
  have hp := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, abs_of_pos hp, hp.ne']
  obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := mem_closure_iff.mp
    (h (mem_closedBall_zero_iff.mpr hw.le)) q hq
  have hvw : ‖v‖ • w = v := by simp [w, smul_smul, hp.ne']
  refine ⟨‖v‖ • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hp.le]
    exact mul_le_of_le_one_right hp.le (mem_ball_zero_iff.mp hx).le
  · rw [S.map_smul]
    nth_rw 1 [← hvw]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hp.le, mul_comm q]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hd.le) hp.le

/-- Sum successive approximate preimages. The ratio is chosen using the distance
from the target to the boundary, so the sum stays inside the open unit ball. -/
private lemma lift_ball [CompleteSpace E]
    (h : closedBall (0 : F) 1 ⊆ closure (S '' ball 0 1)) :
    ball (0 : F) 1 ⊆ S '' ball 0 1 := by
  intro y hy
  have hy' := mem_ball_zero_iff.mp hy
  let q := (1 - ‖y‖) / 2
  have hq : 0 < q := by dsimp [q]; linarith
  have hq' : q < 1 := by dsimp [q]; linarith [norm_nonneg y]
  choose g hg using approximate_preimage S h q hq
  let r (v : F) := v - S (g v)
  let v (n : ℕ) := r^[n] y
  have step (n : ℕ) : v (n + 1) = v n - S (g (v n)) := Function.iterate_succ_apply' r n y
  have hb (n : ℕ) : ‖v n‖ ≤ q ^ n * ‖y‖ := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      rw [step, pow_succ', mul_assoc]
      exact (hg _).2.trans (mul_le_mul_of_nonneg_left ih hq.le)
  have hterm (n : ℕ) : ‖g (v n)‖ ≤ q ^ n * ‖y‖ := (hg _).1.trans (hb n)
  have hgeo := (summable_geometric_of_lt_one hq.le hq').mul_right ‖y‖
  have hsum : Summable (fun n => ‖g (v n)‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeo
  let x := ∑' n, g (v n)
  refine ⟨x, mem_ball_zero_iff.mpr ?_, ?_⟩
  · calc
      ‖x‖ ≤ ∑' n, ‖g (v n)‖ := norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' n : ℕ, q ^ n * ‖y‖ := hsum.tsum_le_tsum hterm hgeo
      _ = ‖y‖ / (1-q) := by rw [tsum_mul_right, tsum_geometric_of_lt_one hq.le hq']; ring
      _ < 1 := (div_lt_one (by linarith)).mpr (by dsimp [q]; linarith)
  · have htel (n : ℕ) : S (∑ i ∈ Finset.range n, g (v i)) = y - v n := by
      induction n with
      | zero => simp [v]
      | succ n ih => rw [Finset.sum_range_succ, map_add, ih, step]; abel
    have hx := (S.continuous.tendsto x).comp hsum.of_norm.hasSum.tendsto_sum_nat
    change Tendsto (fun n => S (∑ i ∈ Finset.range n, g (v i))) atTop (𝓝 (S x)) at hx
    simp only [htel] at hx
    have hv : Tendsto v atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) hb (by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const ‖y‖)
    exact tendsto_nhds_unique hx (by simpa using (tendsto_const_nhds (x := y)).sub hv)

private lemma ball_iff_dual [CompleteSpace E] :
    (∀ φ : StrongDual ℝ F, ‖φ.comp S‖ = ‖φ‖) ↔ S '' ball 0 1 = ball 0 1 := by
  constructor
  · intro h
    refine Subset.antisymm ?_ (lift_ball S (closure_of_dual_isometry S h))
    rintro _ ⟨x, hx, rfl⟩
    apply mem_ball_zero_iff.mpr
    apply lt_of_le_of_lt _ (mem_ball_zero_iff.mp hx)
    apply NormedSpace.norm_le_dual_bound ℝ _ (norm_nonneg _)
    intro φ
    simpa [h, mul_comm] using (φ.comp S).le_opNorm x
  · intro h φ
    rw [← φ.sSup_unit_ball_eq_norm, ← (φ.comp S).sSup_unit_ball_eq_norm, ← h, image_image]
    rfl

end Balls

end OMA.S_mo_498931

open OMA.S_mo_498931

theorem OMA.solution : type_of% @OMA.S_mo_498931.main := by
  intro β _ K _ α S T hT hST
  refine ⟨⟨isometry_of_concentration T hT, concentration_of_isometry T hT⟩, ?_⟩
  have hadj (f : Lp ℝ ∞ α) : (pairing f).comp S = pairing (T f) := by
    ext g
    change pairing f (S g) = pairing (T f) g
    simpa only [pairing_apply] using hST f g
  rw [← ball_iff_dual]
  constructor
  · intro h φ
    obtain ⟨f, rfl⟩ := exists_density φ
    rw [hadj, pairing_norm, pairing_norm]
    exact h f
  · intro h f
    simpa only [hadj, pairing_norm] using h (pairing f)
