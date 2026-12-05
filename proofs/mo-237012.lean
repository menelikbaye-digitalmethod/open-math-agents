import OMAStatements.S_mo_237012

/-!
# Proof of MO 237012: Weak convergence in `H¹(0, 1)` implies weak convergence of `u⁺` and `u⁻`

Proof outline:
1. Embed `H¹(0, 1)` isometrically into the separable Hilbert space
   `ℋ = WithLp 2 (L²([0, 1]) × L²([0, 1]))` via `u ↦ (u, u')`, with image a closed subspace
   `V ⊆ ℋ` (hence itself a separable Hilbert space with `⟪u, v⟫ = h1Inner u v`).
2. For each `x₀ ∈ [0, 1]`, pointwise evaluation `u ↦ u(x₀)` is a bounded linear functional on `V`
   (`|u(x₀)| ≤ ‖u‖_{L²} + ‖u'‖_{L²} ≤ 2 ‖u‖_{H¹}`), so Riesz representation implies that weak
   convergence in `H¹(0, 1)` entails pointwise convergence on `[0, 1]`. Moreover, by the Lebesgue
   differentiation theorem, two elements of `H¹(0, 1)` that agree pointwise on `[0, 1]` have equal
   images in `V`.
3. Prove the 1D Stampacchia lemma via `C¹` smooth approximations
   `ψ_ε(s) = (√(s² + ε²) - ε) · 1_{s ≥ 0}`, density of compactly supported continuous functions
   in `L¹`, the fundamental theorem of calculus, and dominated convergence: `u⁺ = max u 0` belongs
   to `H¹(0, 1)` with weak derivative `1_{u > 0} · u'` and `‖u⁺‖_{H¹} ≤ ‖u‖_{H¹}`.
4. By Banach-Steinhaus on `V`, `‖u_n‖_{H¹} ≤ M`, hence `‖u_n⁺‖_{H¹} ≤ M`. By sequential
   Banach-Alaoglu (`WeakDual.isSeqCompact_closedBall`) on the separable Hilbert space `V`, every
   subsequence of `u_n⁺` has a weakly convergent subsequence in `V`; its weak limit agrees
   pointwise with `u⁺` on `[0, 1]` and therefore equals `u⁺` in `V`. Hence `u_n⁺ ⇀ u⁺` weakly in
   `H¹(0, 1)`. Applying this to `-u_n` yields `u_n⁻ ⇀ u⁻`.
-/

namespace OMA.P_mo_237012

open MeasureTheory Filter Topology OMA.S_mo_237012
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable abbrev μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
noncomputable abbrev L2 := Lp ℝ 2 μ
noncomputable abbrev H2 := WithLp 2 (L2 × L2)

lemma μ_univ : μ Set.univ = 1 := by
  simp [μ, Real.volume_Icc]

lemma μ_real_univ : μ.real Set.univ = 1 := by
  simp [Measure.real]

instance : IsProbabilityMeasure μ := ⟨μ_univ⟩
instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
instance : SecondCountableTopology L2 := inferInstance
instance : SecondCountableTopology H2 :=
  (⟨rfl⟩ : Topology.IsInducing (@WithLp.ofLp 2 (L2 × L2))).secondCountableTopology

lemma q15 (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂μ := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

/-! ### Section 1: Basic properties of `H1` elements and `L²` Cauchy-Schwarz bounds -/

lemma q4 (u : H1) : IntegrableOn u.deriv (Set.Icc (0 : ℝ) 1) volume :=
  u.deriv_memLp.integrable one_le_two

lemma q3 (u : H1) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable u.deriv volume a b := by
  have hsub : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc ha hb
  exact (q4 u).mono_set hsub |>.intervalIntegrable

lemma q36 (u : H1) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    u.val x - u.val y = ∫ t in y..x, u.deriv t := by
  rw [u.eq_integral x hx, u.eq_integral y hy, add_sub_add_left_eq_sub]
  have h0y := q3 u ⟨le_rfl, zero_le_one⟩ hy
  have hyx := q3 u hy hx
  have := intervalIntegral.integral_add_adjacent_intervals h0y hyx
  linarith

lemma q6 (u : H1) : ContinuousOn u.val (Set.Icc (0 : ℝ) 1) := by
  have hInt : IntegrableOn u.deriv (Set.uIcc (0 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact q4 u
  have hprim : ContinuousOn (fun x => u.val 0 + ∫ t in (0 : ℝ)..x, u.deriv t)
      (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_const.add ?_
    have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hInt
    simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using h
  exact hprim.congr (fun x hx => u.eq_integral x hx)

lemma q2 (u : H1) : MemLp u.val 2 μ := by
  have hcont := q6 u
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC x hx

lemma q38 :
    ‖(memLp_const (1 : ℝ) (p := 2) (μ := μ)).toLp (fun _ => (1 : ℝ))‖ = 1 := by
  rw [Lp.norm_toLp, eLpNorm_const (c := (1 : ℝ)) (h0 := by norm_num) (hμ := by simp)]
  simp

lemma q12 {g : ℝ → ℝ} (hg : MemLp g 2 μ) :
    ∫ t, |g t| ∂μ ≤ ‖hg.toLp g‖ := by
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  have hgn : MemLp (fun t => |g t|) 2 μ := by
    simpa [Real.norm_eq_abs] using hg.norm
  have hnorm_eq : ‖hgn.toLp (fun t => |g t|)‖ = ‖hg.toLp g‖ := by
    simp only [Lp.norm_toLp]
    congr 1
    exact eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun t => by simp [Real.norm_eq_abs])
  have hinner : ⟪h1.toLp (fun _ => (1 : ℝ)), hgn.toLp (fun t => |g t|)⟫ = ∫ t, |g t| ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, hgn.coeFn_toLp] with t ht1 ht2
    simp [ht2]
  calc ∫ t, |g t| ∂μ
      = ⟪h1.toLp (fun _ => (1 : ℝ)), hgn.toLp (fun t => |g t|)⟫ := hinner.symm
    _ ≤ ‖h1.toLp (fun _ => (1 : ℝ))‖ * ‖hgn.toLp (fun t => |g t|)‖ := real_inner_le_norm _ _
    _ = ‖hg.toLp g‖ := by rw [q38, one_mul, hnorm_eq]

lemma q11 {g : ℝ → ℝ} (hg : MemLp g 2 μ)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |∫ t in y..x, g t| ≤ ‖hg.toLp g‖ := by
  have hint : Integrable (fun t => |g t|) μ := (hg.integrable one_le_two).norm
  have hsub : Set.uIoc y x ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hy hx)
  calc |∫ t in y..x, g t|
      ≤ ∫ t in Set.uIoc y x, |g t| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm_uIoc (f := g) (a := y) (b := x)
    _ ≤ ∫ t, |g t| ∂μ := by
        exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun t => abs_nonneg _)
          (Filter.Eventually.of_forall fun t ht => hsub ht)
    _ ≤ ‖hg.toLp g‖ := q12 hg

/-! ### Section 2: Isometric embedding `q9 : H1 → H2` and closed Hilbert subspace `V` -/

noncomputable def q9 (u : H1) : H2 :=
  WithLp.toLp 2 ((q2 u).toLp u.val, u.deriv_memLp.toLp u.deriv)

lemma q27 (u : H1) : ‖(q2 u).toLp u.val‖ ≤ ‖q9 u‖ := by
  have h := WithLp.norm_fst_le (x := q9 u)
  simpa [q9] using h

lemma q28 (u : H1) : ‖u.deriv_memLp.toLp u.deriv‖ ≤ ‖q9 u‖ := by
  have h := WithLp.norm_snd_le (x := q9 u)
  simpa [q9] using h

lemma q17 (u : H1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |u.val x| ≤ 2 * ‖q9 u‖ := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |u.val x| ≤ |u.val t| + ‖u.deriv_memLp.toLp u.deriv‖ := by
    intro t ht
    have hsub := q36 u hx ht
    have hbd := q11 u.deriv_memLp hx ht
    calc |u.val x| = |u.val t + (u.val x - u.val t)| := by ring_nf
      _ ≤ |u.val t| + |u.val x - u.val t| := abs_add_le _ _
      _ = |u.val t| + |∫ s in t..x, u.deriv s| := by rw [hsub]
      _ ≤ |u.val t| + ‖u.deriv_memLp.toLp u.deriv‖ := by linarith
  have hint_val : Integrable (fun t => |u.val t|) μ := ((q2 u).integrable one_le_two).norm
  have hmono : ∫ _t, |u.val x| ∂μ ≤ ∫ t, (|u.val t| + ‖u.deriv_memLp.toLp u.deriv‖) ∂μ := by
    refine integral_mono_ae (integrable_const _) (hint_val.add (integrable_const _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact h1 t ht
  rw [integral_const, μ_real_univ, one_smul,
    integral_add hint_val (integrable_const _), integral_const, μ_real_univ, one_smul] at hmono
  have hL2 := q12 (q2 u)
  linarith [q27 u, q28 u]

lemma q16 (u v : H1) : ⟪q9 u, q9 v⟫ = h1Inner u v := by
  rw [q9, q9, WithLp.prod_inner_apply]
  simp only [L2.inner_def, h1Inner, q15]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [(q2 u).coeFn_toLp, (q2 v).coeFn_toLp] with t ht1 ht2
    simp [ht1, ht2, mul_comm]
  · refine integral_congr_ae ?_
    filter_upwards [u.deriv_memLp.coeFn_toLp, v.deriv_memLp.coeFn_toLp] with t ht1 ht2
    simp [ht1, ht2, mul_comm]

def q33 : H1 where
  val := fun _ => 0
  deriv := fun _ => 0
  deriv_memLp := memLp_const 0
  eq_integral := fun _ _ => by simp

def q41 (u v : H1) : H1 where
  val := fun x => u.val x + v.val x
  deriv := fun x => u.deriv x + v.deriv x
  deriv_memLp := u.deriv_memLp.add v.deriv_memLp
  eq_integral := fun x hx => by
    rw [u.eq_integral x hx, v.eq_integral x hx,
      intervalIntegral.integral_add
        (q3 u ⟨le_rfl, zero_le_one⟩ hx)
        (q3 v ⟨le_rfl, zero_le_one⟩ hx)]
    ring

def q21 (c : ℝ) (u : H1) : H1 where
  val := fun x => c * u.val x
  deriv := fun x => c * u.deriv x
  deriv_memLp := u.deriv_memLp.const_mul c
  eq_integral := fun x hx => by
    rw [u.eq_integral x hx, intervalIntegral.integral_const_mul]
    ring

def q30 (u : H1) : H1 := q21 (-1) u

lemma q42 : q9 q33 = 0 := by
  apply (WithLp.equiv 2 (L2 × L2)).injective
  simp only [q9, q33, WithLp.equiv_apply, WithLp.ofLp_zero]
  exact Prod.ext (MemLp.toLp_zero (q2 q33)) (MemLp.toLp_zero q33.deriv_memLp)

lemma q39 (u v : H1) : q9 (q41 u v) = q9 u + q9 v := by
  apply (WithLp.equiv 2 (L2 × L2)).injective
  simp only [q9, q41, WithLp.equiv_apply, WithLp.ofLp_add]
  exact Prod.ext (MemLp.toLp_add (q2 u) (q2 v))
    (MemLp.toLp_add u.deriv_memLp v.deriv_memLp)

lemma q29 (c : ℝ) (u : H1) : q9 (q21 c u) = c • q9 u := by
  apply (WithLp.equiv 2 (L2 × L2)).injective
  simp only [q9, q21, WithLp.equiv_apply, WithLp.ofLp_smul]
  refine Prod.ext ?_ ?_
  · exact MemLp.toLp_const_smul c (q2 u)
  · exact MemLp.toLp_const_smul c u.deriv_memLp

noncomputable def V : Submodule ℝ H2 where
  carrier := Set.range q9
  zero_mem' := ⟨q33, q42⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨q41 u v, q39 u v⟩
  smul_mem' := by
    rintro c _ ⟨u, rfl⟩
    exact ⟨q21 c u, q29 c u⟩

noncomputable def q32 (u : H1) : V := ⟨q9 u, ⟨u, rfl⟩⟩

lemma q23 (u v : H1) : ⟪q32 u, q32 v⟫ = h1Inner u v :=
  q16 u v

lemma q40 : IsClosed (V : Set H2) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq y hseq htend
  choose u hu using hseq
  have hfst : Tendsto (fun n => (q2 (u n)).toLp (u n).val) atTop
      (nhds (WithLp.ofLp y).1) := by
    have h := (WithLp.prod_continuous_ofLp 2 L2 L2).tendsto y |>.comp htend
    have h1 := continuous_fst.tendsto (WithLp.ofLp y) |>.comp h
    refine h1.congr fun n => ?_
    simp [← hu n, q9]
  have hsnd : Tendsto (fun n => (u n).deriv_memLp.toLp (u n).deriv) atTop
      (nhds (WithLp.ofLp y).2) := by
    have h := (WithLp.prod_continuous_ofLp 2 L2 L2).tendsto y |>.comp htend
    have h2 := continuous_snd.tendsto (WithLp.ofLp y) |>.comp h
    refine h2.congr fun n => ?_
    simp [← hu n, q9]
  set f : L2 := (WithLp.ofLp y).1
  set g : L2 := (WithLp.ofLp y).2
  have hg_memLp : MemLp (fun t => g t) 2 μ := Lp.memLp g
  have hf_memLp : MemLp (fun t => f t) 2 μ := Lp.memLp f
  have hg_intOn : IntegrableOn (fun t => g t) (Set.Icc (0 : ℝ) 1) volume :=
    hg_memLp.integrable one_le_two
  let G : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := by
    have hInt : IntegrableOn (fun t => g t) (Set.uIcc (0 : ℝ) 1) volume := by
      rw [Set.uIcc_of_le zero_le_one]
      exact hg_intOn
    simpa [G, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hInt
  have hG_memLp : MemLp G 2 μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
    refine MemLp.of_bound (hG_cont.aestronglyMeasurable measurableSet_Icc) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hC x hx
  have hdiff_G : ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(u n).val x - (u n).val 0 - G x| ≤ ‖(u n).deriv_memLp.toLp (u n).deriv - g‖ := by
    intro n x hx
    have hsub_mem : MemLp ((u n).deriv - fun t => g t) 2 μ :=
      (u n).deriv_memLp.sub hg_memLp
    have hEq : (u n).val x - (u n).val 0 - G x = ∫ t in (0 : ℝ)..x, ((u n).deriv - fun t => g t) t := by
      rw [(u n).eq_integral x hx, add_sub_cancel_left]
      have h1 := q3 (u n) ⟨le_rfl, zero_le_one⟩ hx
      have h2 : IntervalIntegrable (fun t => g t) volume (0 : ℝ) x :=
        (hg_intOn.mono_set (Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable
      simpa [Pi.sub_apply] using (intervalIntegral.integral_sub h1 h2).symm
    rw [hEq]
    have hnorm : ‖hsub_mem.toLp ((u n).deriv - fun t => g t)‖ =
        ‖(u n).deriv_memLp.toLp (u n).deriv - g‖ := by
      congr 1
      rw [MemLp.toLp_sub (u n).deriv_memLp hg_memLp, Lp.toLp_coeFn]
    rw [← hnorm]
    exact q11 hsub_mem hx ⟨le_rfl, zero_le_one⟩
  set c : ℝ := ∫ t, (f t - G t) ∂μ
  have hc_tend : Tendsto (fun n => (u n).val 0) atTop (nhds c) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hfst (ε / 2) (half_pos hε) with ⟨N1, hN1⟩
    rcases Metric.tendsto_atTop.mp hsnd (ε / 2) (half_pos hε) with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 : ‖(q2 (u n)).toLp (u n).val - f‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN1 n (le_trans (le_max_left _ _) hn)
    have hn2 : ‖(u n).deriv_memLp.toLp (u n).deriv - g‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN2 n (le_trans (le_max_right _ _) hn)
    have hint1 : Integrable (fun t => (u n).val t - f t) μ :=
      ((q2 (u n)).sub hf_memLp).integrable one_le_two
    have hint2 : Integrable (fun t => (u n).val t - (u n).val 0 - G t) μ :=
      (((q2 (u n)).sub (memLp_const _)).sub hG_memLp).integrable one_le_two
    have hint_fG : Integrable (fun t => f t - G t) μ :=
      (hf_memLp.sub hG_memLp).integrable one_le_two
    have hrew : (u n).val 0 - c =
        ∫ t, (((u n).val t - f t) - ((u n).val t - (u n).val 0 - G t)) ∂μ := by
      have hconst : (u n).val 0 = ∫ _t, (u n).val 0 ∂μ := by
        rw [integral_const, μ_real_univ, one_smul]
      conv_lhs => rw [hconst]
      rw [← integral_sub (integrable_const _) hint_fG]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
    have hsub_val : MemLp ((u n).val - fun t => f t) 2 μ := (q2 (u n)).sub hf_memLp
    have hnorm_val : ‖hsub_val.toLp ((u n).val - fun t => f t)‖ =
        ‖(q2 (u n)).toLp (u n).val - f‖ := by
      congr 1
      rw [MemLp.toLp_sub (q2 (u n)) hf_memLp, Lp.toLp_coeFn]
    have hbd1 : ∫ t, |(u n).val t - f t| ∂μ ≤ ‖(q2 (u n)).toLp (u n).val - f‖ := by
      rw [← hnorm_val]
      simpa [Pi.sub_apply] using q12 hsub_val
    have hbd2 : ∫ t, |(u n).val t - (u n).val 0 - G t| ∂μ ≤
        ‖(u n).deriv_memLp.toLp (u n).deriv - g‖ := by
      calc ∫ t, |(u n).val t - (u n).val 0 - G t| ∂μ
          ≤ ∫ _t, ‖(u n).deriv_memLp.toLp (u n).deriv - g‖ ∂μ := by
            refine integral_mono_ae hint2.norm (integrable_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            exact hdiff_G n t ht
        _ = ‖(u n).deriv_memLp.toLp (u n).deriv - g‖ := by
            rw [integral_const, μ_real_univ, one_smul]
    have hdist : |(u n).val 0 - c| ≤
        ‖(q2 (u n)).toLp (u n).val - f‖ + ‖(u n).deriv_memLp.toLp (u n).deriv - g‖ := by
      rw [hrew]
      calc |∫ t, (((u n).val t - f t) - ((u n).val t - (u n).val 0 - G t)) ∂μ|
          ≤ ∫ t, |((u n).val t - f t) - ((u n).val t - (u n).val 0 - G t)| ∂μ := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (fun t => ((u n).val t - f t) - ((u n).val t - (u n).val 0 - G t))
        _ ≤ ∫ t, (|(u n).val t - f t| + |(u n).val t - (u n).val 0 - G t|) ∂μ := by
            refine integral_mono (hint1.sub hint2).norm (hint1.norm.add hint2.norm) fun t => ?_
            exact abs_sub _ _
        _ = (∫ t, |(u n).val t - f t| ∂μ) + (∫ t, |(u n).val t - (u n).val 0 - G t| ∂μ) :=
            integral_add hint1.norm hint2.norm
        _ ≤ _ := add_le_add hbd1 hbd2
    rw [Real.dist_eq]
    linarith
  let w : H1 :=
    { val := fun x => c + G x
      deriv := fun t => g t
      deriv_memLp := hg_memLp
      eq_integral := fun x _ => by simp [G] }
  have hw_fst : (q2 w).toLp w.val = f := by
    have htend_w : Tendsto (fun n => (q2 (u n)).toLp (u n).val) atTop
        (nhds ((q2 w).toLp w.val)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases Metric.tendsto_atTop.mp hc_tend (ε / 2) (half_pos hε) with ⟨N1, hN1⟩
      rcases Metric.tendsto_atTop.mp hsnd (ε / 2) (half_pos hε) with ⟨N2, hN2⟩
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have hn1 : |(u n).val 0 - c| < ε / 2 := by
        simpa [Real.dist_eq] using hN1 n (le_trans (le_max_left _ _) hn)
      have hn2 : ‖(u n).deriv_memLp.toLp (u n).deriv - g‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN2 n (le_trans (le_max_right _ _) hn)
      have hpt : ∀ᵐ t ∂μ, ‖((u n).val - w.val) t‖ ≤
          |(u n).val 0 - c| + ‖(u n).deriv_memLp.toLp (u n).deriv - g‖ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Pi.sub_apply, Real.norm_eq_abs]
        have hrew : (u n).val t - w.val t =
            ((u n).val 0 - c) + ((u n).val t - (u n).val 0 - G t) := by
          simp only [w]
          ring
        rw [hrew]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (hdiff_G n t ht))
      have heLp : eLpNorm ((u n).val - w.val) 2 μ ≤
          ENNReal.ofReal (|(u n).val 0 - c| + ‖(u n).deriv_memLp.toLp (u n).deriv - g‖) := by
        have hbd := eLpNorm_le_of_ae_bound (p := 2) hpt
        simpa [μ_univ] using hbd
      rw [dist_eq_norm, ← MemLp.toLp_sub (q2 (u n)) (q2 w), Lp.norm_toLp]
      have hnonneg : 0 ≤ |(u n).val 0 - c| + ‖(u n).deriv_memLp.toLp (u n).deriv - g‖ :=
        add_nonneg (abs_nonneg _) (norm_nonneg _)
      calc (eLpNorm ((u n).val - w.val) 2 μ).toReal
          ≤ (ENNReal.ofReal (|(u n).val 0 - c| +
              ‖(u n).deriv_memLp.toLp (u n).deriv - g‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp
        _ = |(u n).val 0 - c| + ‖(u n).deriv_memLp.toLp (u n).deriv - g‖ :=
            ENNReal.toReal_ofReal hnonneg
        _ < ε := by linarith
    exact tendsto_nhds_unique htend_w hfst
  have hw_snd : w.deriv_memLp.toLp w.deriv = g := Lp.toLp_coeFn g w.deriv_memLp
  refine ⟨w, ?_⟩
  apply (WithLp.equiv 2 (L2 × L2)).injective
  simp only [q9, WithLp.equiv_apply]
  exact Prod.ext hw_fst hw_snd

instance : CompleteSpace V := q40.completeSpace_coe

/-! ### Section 3: Pointwise evaluation functional and uniqueness of `q9` -/

lemma q13 {u v : H1} (h : q9 u = q9 v) :
    Set.EqOn u.val v.val (Set.Icc (0 : ℝ) 1) := by
  have hfst : (q2 u).toLp u.val = (q2 v).toLp v.val := by
    have := congrArg (fun z : H2 => (WithLp.ofLp z).1) h
    simpa [q9] using this
  have hae : u.val =ᵐ[μ] v.val := by
    filter_upwards [(q2 u).coeFn_toLp, (q2 v).coeFn_toLp] with t ht1 ht2
    rw [← ht1, ← ht2, hfst]
  have hU : Set.Icc (0 : ℝ) 1 ⊆ closure (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
  exact MeasureTheory.Measure.eqOn_of_ae_eq hae (q6 u) (q6 v) hU

lemma q24 {u v : H1} (h : Set.EqOn u.val v.val (Set.Icc (0 : ℝ) 1)) :
    q9 u = q9 v := by
  have hfst : (q2 u).toLp u.val = (q2 v).toLp v.val := by
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact h ht
  have hsnd : u.deriv_memLp.toLp u.deriv = v.deriv_memLp.toLp v.deriv := by
    let d : ℝ → ℝ := fun t => u.deriv t - v.deriv t
    have hd_int : IntervalIntegrable d volume (0 : ℝ) 1 :=
      (q3 u ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).sub
        (q3 v ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
    have hzero : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..x, d t = 0 := by
      intro x hx
      rw [intervalIntegral.integral_sub
        (q3 u ⟨le_rfl, zero_le_one⟩ hx)
        (q3 v ⟨le_rfl, zero_le_one⟩ hx)]
      have hu := q36 u hx ⟨le_rfl, zero_le_one⟩
      have hv := q36 v hx ⟨le_rfl, zero_le_one⟩
      have hx_eq := h hx
      have h0_eq := h ⟨le_rfl, zero_le_one⟩
      linarith
    have hae_deriv := hd_int.ae_hasDerivAt_integral
    have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
    have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
    have hae_eq : u.deriv =ᵐ[μ] v.deriv := by
      change ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), u.deriv x = v.deriv x
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae_deriv, hne0, hne1] with x hx hx0 hx1 hxIcc
      have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0), lt_of_le_of_ne hxIcc.2 hx1⟩
      have h1 : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, d t) (d x) x :=
        hx (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hxIcc) 0 (by simp)
      have h2 : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, d t) 0 x := by
        refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hxIoo.1 hxIoo.2] with y hy
        exact hzero y ⟨hy.1.le, hy.2.le⟩
      have hd0 : d x = 0 := h1.unique h2
      linarith [show d x = u.deriv x - v.deriv x from rfl]
    exact MemLp.toLp_congr _ _ hae_eq
  apply (WithLp.equiv 2 (L2 × L2)).injective
  simp only [q9, WithLp.equiv_apply]
  exact Prod.ext hfst hsnd

noncomputable def q44 (x₀ : ℝ) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) : StrongDual ℝ V :=
  LinearMap.mkContinuous
    { toFun := fun v => (Classical.choose v.2).val x₀
      map_add' := fun v w => by
        let u1 := Classical.choose v.2
        have hu1 : q9 u1 = v.1 := Classical.choose_spec v.2
        let u2 := Classical.choose w.2
        have hu2 : q9 u2 = w.1 := Classical.choose_spec w.2
        let u3 := Classical.choose (v + w).2
        have hu3 : q9 u3 = (v + w).1 := Classical.choose_spec (v + w).2
        have heq : q9 u3 = q9 (q41 u1 u2) := by
          rw [hu3, q39, hu1, hu2]
          rfl
        exact q13 heq hx₀
      map_smul' := fun c v => by
        let u1 := Classical.choose v.2
        have hu1 : q9 u1 = v.1 := Classical.choose_spec v.2
        let u2 := Classical.choose (c • v).2
        have hu2 : q9 u2 = (c • v).1 := Classical.choose_spec (c • v).2
        have heq : q9 u2 = q9 (q21 c u1) := by
          rw [hu2, q29, hu1]
          rfl
        simpa [q21] using q13 heq hx₀ }
    2
    (fun v => by
      let u1 := Classical.choose v.2
      have hu1 : q9 u1 = v.1 := Classical.choose_spec v.2
      change ‖u1.val x₀‖ ≤ 2 * ‖v‖
      have hbd := q17 u1 hx₀
      simpa [Real.norm_eq_abs, hu1] using hbd)

lemma q43 (x₀ : ℝ) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (u : H1) :
    q44 x₀ hx₀ (q32 u) = u.val x₀ := by
  change (Classical.choose (q32 u).2).val x₀ = u.val x₀
  exact q13 (Classical.choose_spec (q32 u).2) hx₀

lemma q14 {u : ℕ → H1} {limit : H1} (hu : WeakConvH1 u limit)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => (u n).val x₀) atTop (nhds (limit.val x₀)) := by
  set k : V := (InnerProductSpace.toDual ℝ V).symm (q44 x₀ hx₀) with hk_def
  rcases k.2 with ⟨w, hw⟩
  have hk : k = q32 w := Subtype.ext hw.symm
  have hrepr : ∀ z : H1, z.val x₀ = h1Inner z w := by
    intro z
    rw [← q43 x₀ hx₀ z, ← InnerProductSpace.toDual_symm_apply, ← hk_def, hk, real_inner_comm,
      q23]
  simpa only [← hrepr] using hu w

/-! ### Section 4: 1D Stampacchia lemma (`q1`) -/

noncomputable def q34 (ε s : ℝ) : ℝ :=
  if 0 ≤ s then Real.sqrt (s ^ 2 + ε ^ 2) - ε else 0

noncomputable def q7 (ε s : ℝ) : ℝ :=
  if 0 < s then s / Real.sqrt (s ^ 2 + ε ^ 2) else 0

lemma q10 {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 < Real.sqrt (s ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

lemma q22 {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (q34 ε) (q7 ε s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : q34 ε =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      simp [q34, not_le.mpr (Set.mem_Iio.mp ht)]
    have h0 : q7 ε s = 0 := by simp [q7, not_lt.mpr hs.le]
    rw [h0]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · have h0 : q7 ε 0 = 0 := by simp [q7]
    rw [h0, hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hmem : Set.Ioo (-(δ * ε)) (δ * ε) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by nlinarith) (by nlinarith)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with t ht0 ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht0
    simp only [Real.dist_eq, sub_zero, smul_eq_mul, q34, le_refl, zero_pow two_ne_zero,
      zero_add, Real.sqrt_sq hε.le, sub_self, ↓reduceIte]
    by_cases hpos : 0 ≤ t
    · have htpos : 0 < t := lt_of_le_of_ne hpos (Ne.symm ht0)
      rw [if_pos hpos]
      have hden : 0 < Real.sqrt (t ^ 2 + ε ^ 2) + ε := by linarith [q10 hε t]
      have hrat : t⁻¹ * (Real.sqrt (t ^ 2 + ε ^ 2) - ε) = t / (Real.sqrt (t ^ 2 + ε ^ 2) + ε) := by
        have hsq : (Real.sqrt (t ^ 2 + ε ^ 2) - ε) * (Real.sqrt (t ^ 2 + ε ^ 2) + ε) = t ^ 2 := by
          have : Real.sqrt (t ^ 2 + ε ^ 2) ^ 2 = t ^ 2 + ε ^ 2 :=
            Real.sq_sqrt (by positivity)
          nlinarith
        field_simp [htpos.ne', hden.ne']
        linarith
      rw [hrat, abs_of_nonneg (div_nonneg htpos.le hden.le)]
      have hgt : ε < Real.sqrt (t ^ 2 + ε ^ 2) + ε := by linarith [q10 hε t]
      calc t / (Real.sqrt (t ^ 2 + ε ^ 2) + ε)
          < t / ε := div_lt_div_of_pos_left htpos hε hgt
        _ < δ := (div_lt_iff₀ hε).mpr ht.2
    · rw [if_neg hpos, mul_zero, abs_zero]
      exact hδ
  · have hev : q34 ε =ᶠ[𝓝 s] fun t => Real.sqrt (t ^ 2 + ε ^ 2) - ε := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      simp [q34, (Set.mem_Ioi.mp ht).le]
    have hval : q7 ε s = s / Real.sqrt (s ^ 2 + ε ^ 2) := by simp [q7, hs]
    rw [hval]
    have hd1 : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).add_const (ε ^ 2))
    have hpos : s ^ 2 + ε ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hd2 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + ε ^ 2) - ε)
        (2 * s / (2 * Real.sqrt (s ^ 2 + ε ^ 2))) s := by
      simpa using (hd1.sqrt hpos).sub_const ε
    have hsimp : 2 * s / (2 * Real.sqrt (s ^ 2 + ε ^ 2)) = s / Real.sqrt (s ^ 2 + ε ^ 2) := by
      field_simp [(q10 hε s).ne']
    rw [← hsimp]
    exact hd2.congr_of_eventuallyEq hev

lemma q5 {ε : ℝ} (hε : 0 < ε) : Continuous (q7 ε) := by
  have heq : q7 ε = fun s => if 0 ≤ s then s / Real.sqrt (s ^ 2 + ε ^ 2) else 0 := by
    ext s
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · simp [q7, not_lt.mpr hs.le, not_le.mpr hs]
    · simp [q7]
    · simp [q7, hs, hs.le]
  rw [heq]
  refine Continuous.if_le ?_ continuous_const continuous_const continuous_id (fun s hs => ?_)
  · refine continuous_id.div ?_ (fun s => (q10 hε s).ne')
    exact ((continuous_pow 2).add continuous_const).sqrt
  · simp [← hs]

lemma q8 {ε : ℝ} (hε : 0 < ε) (s : ℝ) : |q7 ε s| ≤ 1 := by
  unfold q7
  split_ifs with hs
  · have hpos := q10 hε s
    rw [abs_of_nonneg (div_nonneg hs.le hpos.le), div_le_one hpos]
    calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs.le).symm
      _ ≤ Real.sqrt (s ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  · simp

lemma q31 (s : ℝ) :
    Tendsto (fun k : ℕ => q34 (1 / ((k : ℝ) + 1)) s) atTop (nhds (max s 0)) := by
  by_cases hs : 0 ≤ s
  · have hmax : max s 0 = s := max_eq_left hs
    rw [hmax]
    have hε : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun k : ℕ => Real.sqrt (s ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) -
        (1 / ((k : ℝ) + 1))) atTop (nhds (Real.sqrt (s ^ 2 + 0 ^ 2) - 0)) :=
      ((tendsto_const_nhds.add (hε.pow 2)).sqrt).sub hε
    simpa [q34, hs, Real.sqrt_sq hs] using h1
  · have hmax : max s 0 = 0 := max_eq_right (le_of_not_ge hs)
    rw [hmax]
    simp [q34, hs]

lemma q37 (s : ℝ) :
    Tendsto (fun k : ℕ => q7 (1 / ((k : ℝ) + 1)) s) atTop (nhds (if 0 < s then (1 : ℝ) else 0)) := by
  by_cases hs : 0 < s
  · rw [if_pos hs]
    have hε : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun k : ℕ => s / Real.sqrt (s ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2))
        atTop (nhds (s / Real.sqrt (s ^ 2 + 0 ^ 2))) := by
      refine tendsto_const_nhds.div ((tendsto_const_nhds.add (hε.pow 2)).sqrt) ?_
      simp [Real.sqrt_sq hs.le, hs.ne']
    simpa [q7, hs, Real.sqrt_sq hs.le, div_self hs.ne'] using h1
  · rw [if_neg hs]
    simp [q7, hs]

lemma q19 (u : H1) {ε : ℝ} (hε : 0 < ε)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    q34 ε (u.val x) - q34 ε (u.val 0) = ∫ t in (0 : ℝ)..x, q7 ε (u.val t) * u.deriv t := by
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator u.deriv
  have hf_int : Integrable f volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (q4 u)
  have hf_memLp : MemLp f 1 volume := (memLp_one_iff_integrable).mpr hf_int
  have hex : ∀ m : ℕ, ∃ g : ℝ → ℝ, Continuous g ∧
      eLpNorm (f - g) 1 volume ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨g, _, hle, hcont, _⟩ :=
      hf_memLp.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top
        (ENNReal.ofReal_pos.mpr hpos).ne'
    exact ⟨g, hcont, hle⟩
  choose g hg_cont hg_le using hex
  have hg_L1 : Tendsto (fun m => ∫ t, |u.deriv t - g m t| ∂μ) atTop (nhds 0) := by
    refine squeeze_zero (fun m => integral_nonneg fun _ => abs_nonneg _) (fun m => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    have hfg_int : Integrable (fun t => |f t - g m t|) volume := by
      have hlt : eLpNorm (f - g m) 1 volume < ⊤ :=
        lt_of_le_of_lt (hg_le m) ENNReal.ofReal_lt_top
      have hmeas : AEStronglyMeasurable (f - g m) volume :=
        hf_int.aestronglyMeasurable.sub (hg_cont m).aestronglyMeasurable
      exact ((memLp_one_iff_integrable).mp ⟨hmeas, hlt⟩).norm
    have h1 : ∫ t, |u.deriv t - g m t| ∂μ ≤ ∫ t, |f t - g m t| ∂volume := by
      have heq : ∫ t, |u.deriv t - g m t| ∂μ = ∫ t in Set.Icc (0 : ℝ) 1, |f t - g m t| ∂volume := by
        refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        simp [f, ht]
      rw [heq]
      exact setIntegral_le_integral hfg_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    have h2 : ∫ t, |f t - g m t| ∂volume = (eLpNorm (f - g m) 1 volume).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm]
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        hfg_int.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun t => ?_
      simp [Pi.sub_apply, Real.enorm_eq_ofReal_abs]
    calc ∫ t, |u.deriv t - g m t| ∂μ
        ≤ ∫ t, |f t - g m t| ∂volume := h1
      _ = (eLpNorm (f - g m) 1 volume).toReal := h2
      _ ≤ (ENNReal.ofReal (1 / ((m : ℝ) + 1))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hg_le m)
      _ = 1 / ((m : ℝ) + 1) := ENNReal.toReal_ofReal hpos
  let v : ℕ → ℝ → ℝ := fun m t => u.val 0 + ∫ s in (0 : ℝ)..t, g m s
  have hv_ftc : ∀ m : ℕ, q34 ε (v m x) - q34 ε (v m 0) =
      ∫ t in (0 : ℝ)..x, q7 ε (v m t) * g m t := by
    intro m
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun s => q34 ε (v m s)) (q7 ε (v m t) * g m t) t := by
      intro t _
      have hv_d : HasDerivAt (v m) (g m t) t := by
        simpa [v] using
          (intervalIntegral.integral_hasDerivAt_right
            ((hg_cont m).intervalIntegrable 0 t)
            ((hg_cont m).stronglyMeasurableAtFilter volume (𝓝 t))
            (hg_cont m).continuousAt).const_add (u.val 0)
      exact (q22 hε (v m t)).comp t hv_d
    have hint : IntervalIntegrable (fun t => q7 ε (v m t) * g m t) volume (0 : ℝ) x := by
      have hv_cont : Continuous (v m) :=
        continuous_const.add
          (intervalIntegral.continuous_primitive (fun a b => (hg_cont m).intervalIntegrable a b) 0)
      exact (((q5 hε).comp hv_cont).mul (hg_cont m)).intervalIntegrable 0 x
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hv_tend : ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun m => v m t) atTop (nhds (u.val t)) := by
    intro t ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hg_L1
    rw [Real.norm_eq_abs, u.eq_integral t ht]
    have hsub : v m t - (u.val 0 + ∫ s in (0 : ℝ)..t, u.deriv s) =
        -(∫ s in (0 : ℝ)..t, (u.deriv s - g m s)) := by
      simp only [v]
      rw [intervalIntegral.integral_sub
        (q3 u ⟨le_rfl, zero_le_one⟩ ht)
        ((hg_cont m).intervalIntegrable 0 t)]
      ring
    rw [hsub, abs_neg]
    have hint_diff : Integrable (fun s => |u.deriv s - g m s|) μ :=
      ((q4 u).sub (hg_cont m).continuousOn.integrableOn_Icc).norm
    calc |∫ s in (0 : ℝ)..t, (u.deriv s - g m s)|
        ≤ ∫ s in Set.uIoc (0 : ℝ) t, |u.deriv s - g m s| := by
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm_uIoc
              (f := fun s => u.deriv s - g m s) (a := (0 : ℝ)) (b := t)
      _ ≤ ∫ s, |u.deriv s - g m s| ∂μ := by
          refine setIntegral_mono_set hint_diff (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_
          exact Filter.Eventually.of_forall fun s hs =>
            (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht)) hs
  have hLHS : Tendsto (fun m => q34 ε (v m x) - q34 ε (v m 0)) atTop
      (nhds (q34 ε (u.val x) - q34 ε (u.val 0))) := by
    have hcont_psi : Continuous (q34 ε) :=
      continuous_iff_continuousAt.mpr fun s => (q22 hε s).continuousAt
    have h1 := (hcont_psi.tendsto (u.val x)).comp (hv_tend x hx)
    have h2 := (hcont_psi.tendsto (u.val 0)).comp (hv_tend 0 ⟨le_rfl, zero_le_one⟩)
    exact h1.sub h2
  have hRHS : Tendsto (fun m => ∫ t in (0 : ℝ)..x, q7 ε (v m t) * g m t) atTop
      (nhds (∫ t in (0 : ℝ)..x, q7 ε (u.val t) * u.deriv t)) := by
    have hIoc_sub : Set.Ioc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hx.2)
    have hterm2 : Tendsto (fun m => ∫ t in Set.Ioc (0 : ℝ) x,
        (q7 ε (v m t) - q7 ε (u.val t)) * u.deriv t) atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∫ _t in Set.Ioc (0 : ℝ) x, (0 : ℝ) := by simp
      conv_rhs => rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun t => 2 * |u.deriv t|) ?_ ?_ ?_ ?_
      · intro m
        have hv_cont : Continuous (v m) :=
          continuous_const.add
            (intervalIntegral.continuous_primitive (fun a b => (hg_cont m).intervalIntegrable a b) 0)
        have h1 : AEStronglyMeasurable (fun t => q7 ε (v m t))
            (volume.restrict (Set.Ioc (0 : ℝ) x)) :=
          ((q5 hε).comp hv_cont).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun t => q7 ε (u.val t))
            (volume.restrict (Set.Ioc (0 : ℝ) x)) :=
          ((q5 hε).comp_continuousOn
            ((q6 u).mono hIoc_sub)).aestronglyMeasurable measurableSet_Ioc
        exact (h1.sub h2).mul ((q4 u).mono_set hIoc_sub).aestronglyMeasurable
      · exact ((q4 u).mono_set hIoc_sub).norm.const_mul 2
      · intro m
        filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |q7 ε (v m t) - q7 ε (u.val t)| ≤ 2 := by
          calc |q7 ε (v m t) - q7 ε (u.val t)|
              ≤ |q7 ε (v m t)| + |q7 ε (u.val t)| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (q8 hε _) (q8 hε _)
            _ = 2 := by norm_num
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans hx.2⟩
        have ht1 := ((q5 hε).tendsto (u.val t)).comp (hv_tend t htIcc)
        simpa using (ht1.sub (tendsto_const_nhds (x := q7 ε (u.val t)))).mul_const (u.deriv t)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
      (by simpa using hg_L1.add hterm2.norm)
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    have hint_A : IntegrableOn (fun t => q7 ε (v m t) * g m t) (Set.Ioc (0 : ℝ) x) volume := by
      have hv_cont : Continuous (v m) :=
        continuous_const.add
          (intervalIntegral.continuous_primitive (fun a b => (hg_cont m).intervalIntegrable a b) 0)
      exact (((q5 hε).comp hv_cont).mul (hg_cont m)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hint_B : IntegrableOn (fun t => q7 ε (u.val t) * u.deriv t) (Set.Ioc (0 : ℝ) x) volume := by
      refine Integrable.mono' ((q4 u).mono_set hIoc_sub).norm ?_ ?_
      · have h2 : AEStronglyMeasurable (fun t => q7 ε (u.val t))
            (volume.restrict (Set.Ioc (0 : ℝ) x)) :=
          ((q5 hε).comp_continuousOn
            ((q6 u).mono hIoc_sub)).aestronglyMeasurable measurableSet_Ioc
        exact h2.mul ((q4 u).mono_set hIoc_sub).aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul]
        calc |q7 ε (u.val t)| * |u.deriv t| ≤ 1 * |u.deriv t| :=
              mul_le_mul_of_nonneg_right (q8 hε _) (abs_nonneg _)
          _ = |u.deriv t| := one_mul _
    have hint_C : IntegrableOn (fun t => q7 ε (v m t) * (g m t - u.deriv t))
        (Set.Ioc (0 : ℝ) x) volume := by
      have hv_cont : Continuous (v m) :=
        continuous_const.add
          (intervalIntegral.continuous_primitive (fun a b => (hg_cont m).intervalIntegrable a b) 0)
      have hdiff_int : IntegrableOn (fun t => g m t - u.deriv t) (Set.Ioc (0 : ℝ) x) volume :=
        ((hg_cont m).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).sub
          ((q4 u).mono_set hIoc_sub)
      refine Integrable.mono' hdiff_int.norm ?_ ?_
      · exact ((q5 hε).comp hv_cont).aestronglyMeasurable.mul
          hdiff_int.aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul]
        calc |q7 ε (v m t)| * |g m t - u.deriv t| ≤ 1 * |g m t - u.deriv t| :=
              mul_le_mul_of_nonneg_right (q8 hε _) (abs_nonneg _)
          _ = |g m t - u.deriv t| := one_mul _
    have hint_D : IntegrableOn (fun t => (q7 ε (v m t) - q7 ε (u.val t)) * u.deriv t)
        (Set.Ioc (0 : ℝ) x) volume := by
      refine Integrable.mono' (((q4 u).mono_set hIoc_sub).norm.const_mul 2) ?_ ?_
      · have hv_cont : Continuous (v m) :=
          continuous_const.add
            (intervalIntegral.continuous_primitive (fun a b => (hg_cont m).intervalIntegrable a b) 0)
        have h1 : AEStronglyMeasurable (fun t => q7 ε (v m t))
            (volume.restrict (Set.Ioc (0 : ℝ) x)) :=
          ((q5 hε).comp hv_cont).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun t => q7 ε (u.val t))
            (volume.restrict (Set.Ioc (0 : ℝ) x)) :=
          ((q5 hε).comp_continuousOn
            ((q6 u).mono hIoc_sub)).aestronglyMeasurable measurableSet_Ioc
        exact (h1.sub h2).mul ((q4 u).mono_set hIoc_sub).aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |q7 ε (v m t) - q7 ε (u.val t)| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [q8 hε (v m t), q8 hε (u.val t)])
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hsplit : (∫ t in Set.Ioc (0 : ℝ) x, q7 ε (v m t) * g m t) -
        (∫ t in Set.Ioc (0 : ℝ) x, q7 ε (u.val t) * u.deriv t) =
        (∫ t in Set.Ioc (0 : ℝ) x, q7 ε (v m t) * (g m t - u.deriv t)) +
        (∫ t in Set.Ioc (0 : ℝ) x, (q7 ε (v m t) - q7 ε (u.val t)) * u.deriv t) := by
      rw [← integral_sub hint_A hint_B, ← integral_add hint_C hint_D]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
    rw [hsplit]
    have hfirst : ‖∫ t in Set.Ioc (0 : ℝ) x, q7 ε (v m t) * (g m t - u.deriv t)‖ ≤
        ∫ t, |u.deriv t - g m t| ∂μ := by
      have hint_diff : IntegrableOn (fun s => |u.deriv s - g m s|) (Set.Icc (0 : ℝ) 1) volume :=
        ((q4 u).sub (hg_cont m).continuousOn.integrableOn_Icc).norm
      calc ‖∫ t in Set.Ioc (0 : ℝ) x, q7 ε (v m t) * (g m t - u.deriv t)‖
          ≤ ∫ t in Set.Ioc (0 : ℝ) x, ‖q7 ε (v m t) * (g m t - u.deriv t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioc (0 : ℝ) x, |u.deriv t - g m t| := by
            refine integral_mono hint_C.norm (hint_diff.mono_set hIoc_sub) fun t => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
            calc |q7 ε (v m t)| * |u.deriv t - g m t| ≤ 1 * |u.deriv t - g m t| :=
                  mul_le_mul_of_nonneg_right (q8 hε _) (abs_nonneg _)
              _ = |u.deriv t - g m t| := one_mul _
        _ ≤ ∫ t, |u.deriv t - g m t| ∂μ :=
            setIntegral_mono_set hint_diff (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (Filter.Eventually.of_forall fun _ ht => hIoc_sub ht)
    exact (norm_add_le _ _).trans (add_le_add hfirst (le_of_eq (Real.norm_eq_abs _)))
  exact tendsto_nhds_unique (hLHS.congr hv_ftc) hRHS

lemma q25 (u : H1) :
    MemLp (fun t => if 0 < u.val t then u.deriv t else 0) 2 μ := by
  have hS : MeasurableSet ({t : ℝ | 0 < u.val t} ∩ Set.Icc (0 : ℝ) 1) := by
    have hopen : IsOpen ((fun x : Set.Icc (0 : ℝ) 1 => u.val x) ⁻¹' Set.Ioi (0 : ℝ)) :=
      isOpen_Ioi.preimage (q6 u).domRestrict
    rcases isOpen_induced_iff.mp hopen with ⟨U, hU_open, hU_eq⟩
    have heq : U ∩ Set.Icc (0 : ℝ) 1 = {t : ℝ | 0 < u.val t} ∩ Set.Icc (0 : ℝ) 1 := by
      ext t
      constructor
      · rintro ⟨htU, htI⟩
        have hmem : (⟨t, htI⟩ : Set.Icc (0 : ℝ) 1) ∈
            ((fun x : Set.Icc (0 : ℝ) 1 => u.val x) ⁻¹' Set.Ioi (0 : ℝ)) := by
          rw [← hU_eq]
          exact htU
        exact ⟨hmem, htI⟩
      · rintro ⟨htp, htI⟩
        have hmem : (⟨t, htI⟩ : Set.Icc (0 : ℝ) 1) ∈ ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' U := by
          rw [hU_eq]
          exact htp
        exact ⟨hmem, htI⟩
    rw [← heq]
    exact hU_open.measurableSet.inter measurableSet_Icc
  have hind : MemLp (({t : ℝ | 0 < u.val t} ∩ Set.Icc (0 : ℝ) 1).indicator u.deriv) 2 μ :=
    u.deriv_memLp.indicator hS
  refine hind.ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  by_cases hpos : 0 < u.val t
  · simp [Set.indicator, hpos, ht]
  · simp [Set.indicator, hpos]

noncomputable def q1 (u : H1) : H1 where
  val := fun x => max (u.val x) 0
  deriv := fun t => if 0 < u.val t then u.deriv t else 0
  deriv_memLp := q25 u
  eq_integral := fun x hx => by
    have hstep : ∀ k : ℕ,
        q34 (1 / ((k : ℝ) + 1)) (u.val x) - q34 (1 / ((k : ℝ) + 1)) (u.val 0) =
        ∫ t in (0 : ℝ)..x, q7 (1 / ((k : ℝ) + 1)) (u.val t) * u.deriv t :=
      fun k => q19 u (by positivity) hx
    have hLHS : Tendsto (fun k : ℕ =>
        q34 (1 / ((k : ℝ) + 1)) (u.val x) - q34 (1 / ((k : ℝ) + 1)) (u.val 0))
        atTop (nhds (max (u.val x) 0 - max (u.val 0) 0)) :=
      (q31 (u.val x)).sub (q31 (u.val 0))
    have hIoc_sub : Set.Ioc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hx.2)
    have hRHS : Tendsto (fun k : ℕ =>
        ∫ t in (0 : ℝ)..x, q7 (1 / ((k : ℝ) + 1)) (u.val t) * u.deriv t)
        atTop (nhds (∫ t in (0 : ℝ)..x, if 0 < u.val t then u.deriv t else 0)) := by
      simp_rw [intervalIntegral.integral_of_le hx.1]
      refine tendsto_integral_of_dominated_convergence (fun t => |u.deriv t|) ?_ ?_ ?_ ?_
      · intro k
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have h1 : AEStronglyMeasurable (fun t => q7 (1 / ((k : ℝ) + 1)) (u.val t))
            (volume.restrict (Set.Ioc (0 : ℝ) x)) :=
          ((q5 hpos).comp_continuousOn
            ((q6 u).mono hIoc_sub)).aestronglyMeasurable measurableSet_Ioc
        exact h1.mul ((q4 u).mono_set hIoc_sub).aestronglyMeasurable
      · exact ((q4 u).mono_set hIoc_sub).norm
      · intro k
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul]
        calc |q7 (1 / ((k : ℝ) + 1)) (u.val t)| * |u.deriv t|
            ≤ 1 * |u.deriv t| :=
              mul_le_mul_of_nonneg_right (q8 hpos _) (abs_nonneg _)
          _ = |u.deriv t| := one_mul _
      · filter_upwards with t
        have ht := (q37 (u.val t)).mul_const (u.deriv t)
        simpa [ite_mul, one_mul, zero_mul] using ht
    have heq := tendsto_nhds_unique (hLHS.congr hstep) hRHS
    linarith

lemma q20 (u : H1) : ‖q32 (q1 u)‖ ≤ ‖q32 u‖ := by
  change ‖q9 (q1 u)‖ ≤ ‖q9 u‖
  have h1 : ‖(q2 (q1 u)).toLp (q1 u).val‖ ≤
      ‖(q2 u).toLp u.val‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    refine ENNReal.toReal_mono (q2 u).eLpNorm_ne_top ?_
    refine eLpNorm_mono fun t => ?_
    simp only [q1, Real.norm_eq_abs]
    rcases le_or_gt (u.val t) 0 with h | h
    · rw [max_eq_right h, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left h.le, abs_of_pos h]
  have h2 : ‖(q1 u).deriv_memLp.toLp (q1 u).deriv‖ ≤
      ‖u.deriv_memLp.toLp u.deriv‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    refine ENNReal.toReal_mono u.deriv_memLp.eLpNorm_ne_top ?_
    refine eLpNorm_mono fun t => ?_
    simp only [q1, Real.norm_eq_abs]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  have hsq : ‖q9 (q1 u)‖ ^ 2 ≤ ‖q9 u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [q9, WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [norm_nonneg ((q2 (q1 u)).toLp (q1 u).val),
      norm_nonneg ((q1 u).deriv_memLp.toLp (q1 u).deriv)]
  nlinarith [norm_nonneg (q9 (q1 u)), norm_nonneg (q9 u)]

/-! ### Section 5: Banach-Steinhaus, sequential Banach-Alaoglu, and main theorem -/

lemma q26 {u : ℕ → H1} {limit : H1} (hu : WeakConvH1 u limit) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖q32 (u n)‖ ≤ M := by
  let g : ℕ → V →L[ℝ] ℝ := fun n => (InnerProductSpace.toDual ℝ V (q32 (u n)) : V →L[ℝ] ℝ)
  have hpt : ∀ v : V, ∃ C : ℝ, ∀ n : ℕ, ‖g n v‖ ≤ C := by
    intro v
    rcases v.2 with ⟨w, hw⟩
    have hv : v = q32 w := Subtype.ext hw.symm
    have ht : Tendsto (fun n => g n v) atTop (nhds (h1Inner limit w)) := by
      have heq : (fun n => g n v) = fun n => h1Inner (u n) w := by
        ext n
        rw [hv]
        change (InnerProductSpace.toDual ℝ V (q32 (u n))) (q32 w) = h1Inner (u n) w
        rw [InnerProductSpace.toDual_apply_apply, q23]
      rw [heq]
      exact hu w
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).subset_closedBall (0 : ℝ)
    refine ⟨C, fun n => ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨n, rfl⟩
  obtain ⟨M, hM⟩ := banach_steinhaus hpt
  refine ⟨max M 0, le_max_right _ _, fun n => ?_⟩
  have hnorm : ‖q32 (u n)‖ = ‖g n‖ := ((InnerProductSpace.toDual ℝ V).norm_map (q32 (u n))).symm
  rw [hnorm]
  exact (hM n).trans (le_max_left _ _)

lemma q18 {u : ℕ → H1} {limit : H1} (hu : WeakConvH1 u limit) :
    WeakConvH1 (fun n => q1 (u n)) (q1 limit) := by
  obtain ⟨M, _, hM⟩ := q26 hu
  intro v
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfar⟩
  have hex : ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      ε ≤ |h1Inner (q1 (u n)) v - h1Inner (q1 limit) v| := by
    intro N
    rcases hfar (N + 1) with ⟨n, hn, hge⟩
    exact ⟨n, by omega, by simpa [Real.dist_eq] using hge⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0))
    (fun _ prev => Classical.choose (hex prev))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    (Classical.choose_spec (hex (φ k))).1
  have hφ_far : ∀ k : ℕ,
      ε ≤ |h1Inner (q1 (u (φ k))) v - h1Inner (q1 limit) v| := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ k => exact (Classical.choose_spec (hex (φ k))).2
  let f : ℕ → WeakDual ℝ V :=
    fun k => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ V (q32 (q1 (u (φ k)))))
  have hf_mem : ∀ k : ℕ, f k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) M := by
    intro k
    have hbd : ‖InnerProductSpace.toDual ℝ V (q32 (q1 (u (φ k))))‖ ≤ M := by
      rw [(InnerProductSpace.toDual ℝ V).norm_map]
      exact (q20 (u (φ k))).trans (hM (φ k))
    exact (dist_zero_right (InnerProductSpace.toDual ℝ V (q32 (q1 (u (φ k)))))).trans_le hbd
  have hcompact : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) M) :=
    WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := V) 0 M
  rcases hcompact hf_mem with ⟨w', _, ψ, hψ_strict, hψ_tend⟩
  let wV : V := (InnerProductSpace.toDual ℝ V).symm (WeakDual.toStrongDual w')
  rcases wV.2 with ⟨w, hw⟩
  have hwV : wV = q32 w := Subtype.ext hw.symm
  have hweak_sub : ∀ z : H1,
      Tendsto (fun j => h1Inner (q1 (u (φ (ψ j)))) z) atTop (nhds (h1Inner w z)) := by
    intro z
    have hev := ((WeakDual.eval_continuous (q32 z)).tendsto w').comp hψ_tend
    refine hev.congr' (Filter.Eventually.of_forall fun j => ?_) |>.trans ?_
    · change (InnerProductSpace.toDual ℝ V (q32 (q1 (u (φ (ψ j)))))) (q32 z) =
        h1Inner (q1 (u (φ (ψ j)))) z
      rw [InnerProductSpace.toDual_apply_apply, q23]
    · have hwz : w' (q32 z) = h1Inner w z := by
        change (WeakDual.toStrongDual w') (q32 z) = h1Inner w z
        rw [← InnerProductSpace.toDual_symm_apply,
          ← show wV = (InnerProductSpace.toDual ℝ V).symm (WeakDual.toStrongDual w') from rfl,
          hwV, q23]
      rw [hwz]
  have hw_eqOn : Set.EqOn w.val (q1 limit).val (Set.Icc (0 : ℝ) 1) := by
    intro x₀ hx₀
    have h1 : Tendsto (fun j => (q1 (u (φ (ψ j)))).val x₀) atTop (nhds (w.val x₀)) :=
      q14 hweak_sub hx₀
    have h2 : Tendsto (fun j => (q1 (u (φ (ψ j)))).val x₀) atTop
        (nhds ((q1 limit).val x₀)) := by
      have hu_x₀ := (q14 hu hx₀).comp (hφ_strict.comp hψ_strict).tendsto_atTop
      exact hu_x₀.max tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hw_eq : q9 w = q9 (q1 limit) := q24 hw_eqOn
  have hv_tend : Tendsto (fun j => h1Inner (q1 (u (φ (ψ j)))) v) atTop
      (nhds (h1Inner (q1 limit) v)) := by
    have h1 := hweak_sub v
    have h2 : h1Inner w v = h1Inner (q1 limit) v := by
      rw [← q16, ← q16, hw_eq]
    rwa [h2] at h1
  rcases (Metric.tendsto_atTop.mp hv_tend ε hε) with ⟨J, hJ⟩
  have hlt := hJ J le_rfl
  rw [Real.dist_eq] at hlt
  linarith [hφ_far (ψ J)]

lemma q35 {u : ℕ → H1} {limit : H1} (hu : WeakConvH1 u limit) :
    WeakConvH1 (fun n => q30 (u n)) (q30 limit) := by
  intro v
  have heq : ∀ z : H1, h1Inner (q30 z) v = -h1Inner z v := by
    intro z
    rw [← q16, ← q16, q30, q29, real_inner_smul_left]
    ring
  simp_rw [heq]
  exact (hu v).neg

end OMA.P_mo_237012

theorem OMA.solution : type_of% @OMA.S_mo_237012.main := by
  intro u limit hu
  refine ⟨⟨fun n => OMA.P_mo_237012.q1 (u n), OMA.P_mo_237012.q1 limit,
      fun _ _ _ => rfl, fun _ _ => rfl, OMA.P_mo_237012.q18 hu⟩,
    ⟨fun n => OMA.P_mo_237012.q1 (OMA.P_mo_237012.q30 (u n)),
      OMA.P_mo_237012.q1 (OMA.P_mo_237012.q30 limit),
      fun _ _ _ => by simp [OMA.P_mo_237012.q1, OMA.P_mo_237012.q30, OMA.P_mo_237012.q21],
      fun _ _ => by simp [OMA.P_mo_237012.q1, OMA.P_mo_237012.q30, OMA.P_mo_237012.q21],
      OMA.P_mo_237012.q18 (OMA.P_mo_237012.q35 hu)⟩⟩
