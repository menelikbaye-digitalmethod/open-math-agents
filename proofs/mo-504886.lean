import OMAStatements.S_mo_504886

/-!
Proof of mo-504886: every closed, connected `d`-dimensional `C^{1,1}` hypersurface `S ⊆ ℝ^{d+1}`
(`d ≥ 1`) has a point where the shape operator exists, the second fundamental form is positive
definite, and the Gauss curvature is strictly positive.
-/

namespace MO504886Proof

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace Matrix

open OMA.S_mo_504886

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Coordinate projections and `snocEuclid` -/

private noncomputable def initEuclid (d : ℕ) (x : E (d + 1)) : E d :=
  WithLp.toLp 2 (Fin.init (WithLp.ofLp x))

private noncomputable def lastEuclid (d : ℕ) (x : E (d + 1)) : ℝ :=
  WithLp.ofLp x (Fin.last d)

private lemma snocEuclid_init_last (d : ℕ) (x : E (d + 1)) :
    snocEuclid d (initEuclid d x) (lastEuclid d x) = x := by
  ext i
  simp [snocEuclid, initEuclid, lastEuclid, Fin.snoc_init_self]

private lemma initEuclid_snocEuclid (d : ℕ) (y : E d) (t : ℝ) :
    initEuclid d (snocEuclid d y t) = y := by
  ext i
  simp [snocEuclid, initEuclid, Fin.init_snoc]

private lemma lastEuclid_snocEuclid (d : ℕ) (y : E d) (t : ℝ) :
    lastEuclid d (snocEuclid d y t) = t := by
  simp [snocEuclid, lastEuclid, Fin.snoc_last]

private lemma snocEuclid_add (d : ℕ) (y₁ y₂ : E d) (t₁ t₂ : ℝ) :
    snocEuclid d (y₁ + y₂) (t₁ + t₂) = snocEuclid d y₁ t₁ + snocEuclid d y₂ t₂ := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [snocEuclid, Fin.snoc_last]
  · simp [snocEuclid, Fin.snoc_castSucc]

private lemma snocEuclid_sub (d : ℕ) (y₁ y₂ : E d) (t₁ t₂ : ℝ) :
    snocEuclid d (y₁ - y₂) (t₁ - t₂) = snocEuclid d y₁ t₁ - snocEuclid d y₂ t₂ := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [snocEuclid, Fin.snoc_last]
  · simp [snocEuclid, Fin.snoc_castSucc]

private lemma snocEuclid_zero (d : ℕ) :
    snocEuclid d (0 : E d) 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [snocEuclid, Fin.snoc_last]
  · simp [snocEuclid, Fin.snoc_castSucc]

private lemma initEuclid_zero (d : ℕ) :
    initEuclid d (0 : E (d + 1)) = 0 := by
  ext i
  simp [initEuclid, Fin.init]

private lemma norm_sq_snocEuclid (d : ℕ) (y : E d) (t : ℝ) :
    ‖snocEuclid d y t‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [snocEuclid, Fin.snoc_castSucc, Fin.snoc_last]

private lemma continuous_initEuclid (d : ℕ) : Continuous (initEuclid d) := by
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  simpa [Fin.init] using (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) i.castSucc)

private noncomputable def flipLastEquiv (d : ℕ) : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1) where
  toFun x := snocEuclid d (initEuclid d x) (-lastEuclid d x)
  invFun x := snocEuclid d (initEuclid d x) (-lastEuclid d x)
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [snocEuclid, lastEuclid, Fin.snoc_last]
      ring
    · simp [snocEuclid, initEuclid, Fin.snoc_castSucc, Fin.init]
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [snocEuclid, lastEuclid, Fin.snoc_last]
    · simp [snocEuclid, initEuclid, Fin.snoc_castSucc, Fin.init]
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [snocEuclid, lastEuclid, Fin.snoc_last]
    · simp [snocEuclid, initEuclid, Fin.snoc_castSucc, Fin.init]
  right_inv x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [snocEuclid, lastEuclid, Fin.snoc_last]
    · simp [snocEuclid, initEuclid, Fin.snoc_castSucc, Fin.init]
  norm_map' x := by
    change ‖snocEuclid d (initEuclid d x) (-lastEuclid d x)‖ = ‖x‖
    have h1 : ‖snocEuclid d (initEuclid d x) (-lastEuclid d x)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_snocEuclid, neg_sq, ← norm_sq_snocEuclid, snocEuclid_init_last]
    nlinarith [norm_nonneg (snocEuclid d (initEuclid d x) (-lastEuclid d x)), norm_nonneg x]

private lemma flipLastEquiv_snoc (d : ℕ) (y : E d) (t : ℝ) :
    flipLastEquiv d (snocEuclid d y t) = snocEuclid d y (-t) := by
  change snocEuclid d (initEuclid d (snocEuclid d y t)) (-lastEuclid d (snocEuclid d y t)) = _
  rw [initEuclid_snocEuclid, lastEuclid_snocEuclid]

private lemma flipLastEquiv_symm_eq (d : ℕ) (x : E (d + 1)) :
    (flipLastEquiv d).symm x = flipLastEquiv d x := rfl

/-! ### Chart transformations: sign flip and recentering -/

private lemma chart_flipLast {d : ℕ} {S : Set (E (d + 1))} {p : E (d + 1)}
    {T : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1)} {U : Set (E (d + 1))} {δ : ℝ} {u : E d → ℝ}
    (hc : IsC11GraphChart d S p T U δ u) :
    IsC11GraphChart d S p ((flipLastEquiv d).trans T) U δ (-u) := by
  rcases hc with ⟨hUopen, hpU, hδ, hdiff, ⟨L, hLip⟩, hu0, hSU⟩
  refine ⟨hUopen, hpU, hδ, ?_, ⟨L, ?_⟩, ?_, ?_⟩
  · intro y hy
    exact (hdiff y hy).neg
  · have hneg : fderiv ℝ (-u) = -(fderiv ℝ u) := by
      ext y v
      simp [fderiv_neg]
    rw [hneg]
    intro y₁ hy₁ y₂ hy₂
    simpa [edist_neg_neg] using hLip hy₁ hy₂
  · simp [hu0]
  · rw [hSU]
    ext x
    constructor <;> rintro ⟨y, hy, rfl⟩
    · refine ⟨y, hy, ?_⟩
      simp [LinearIsometryEquiv.trans_apply, flipLastEquiv_snoc]
    · refine ⟨y, hy, ?_⟩
      simp [LinearIsometryEquiv.trans_apply, flipLastEquiv_snoc]

private lemma fderiv_shift {d : ℕ} (u : E d → ℝ) (y₀ z : E d) :
    fderiv ℝ (fun w : E d => u (y₀ + w) - u y₀) z = fderiv ℝ u (y₀ + z) := by
  rw [fderiv_sub_const, fderiv_comp_add_left]

private lemma chart_recenter {d : ℕ} {S : Set (E (d + 1))} {p : E (d + 1)}
    {T : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1)} {U : Set (E (d + 1))} {δ : ℝ} {u : E d → ℝ}
    (hc : IsC11GraphChart d S p T U δ u) {y₀ : E d} (hy₀ : y₀ ∈ ball (0 : E d) δ) :
    let q := p + T (snocEuclid d y₀ (u y₀))
    let δ' := δ - ‖y₀‖
    let u' := fun z : E d => u (y₀ + z) - u y₀
    let U' := U ∩ (fun x : E (d + 1) => initEuclid d (T.symm (x - q))) ⁻¹' ball (0 : E d) δ'
    q ∈ S ∧ IsC11GraphChart d S q T U' δ' u' ∧
    (DifferentiableAt ℝ (fderiv ℝ u) y₀ → DifferentiableAt ℝ (fderiv ℝ u') 0) ∧
    firstFundamentalForm d u' 0 = firstFundamentalForm d u y₀ ∧
    hessianMatrix d u' 0 = hessianMatrix d u y₀ ∧
    secondFundamentalForm d u' 0 = secondFundamentalForm d u y₀ ∧
    gaussCurvature d u' 0 = gaussCurvature d u y₀ := by
  rcases hc with ⟨hUopen, hpU, hδ, hdiff, ⟨L, hLip⟩, hu0, hSU⟩
  dsimp only
  set q := p + T (snocEuclid d y₀ (u y₀))
  set δ' := δ - ‖y₀‖
  set u' : E d → ℝ := fun z => u (y₀ + z) - u y₀
  set U' : Set (E (d + 1)) :=
    U ∩ (fun x : E (d + 1) => initEuclid d (T.symm (x - q))) ⁻¹' ball (0 : E d) δ'
  have hδ' : 0 < δ' := by
    have : ‖y₀‖ < δ := by simpa [mem_ball, dist_zero_right] using hy₀
    linarith
  have hqSU : q ∈ S ∩ U := by
    rw [hSU]
    exact ⟨y₀, hy₀, rfl⟩
  have hadd_mem : ∀ z ∈ ball (0 : E d) δ', y₀ + z ∈ ball (0 : E d) δ := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz ⊢
    calc ‖y₀ + z‖ ≤ ‖y₀‖ + ‖z‖ := norm_add_le y₀ z
      _ < ‖y₀‖ + δ' := by linarith
      _ = δ := by ring
  have hgraph_eq : ∀ z : E d,
      q + T (snocEuclid d z (u' z)) = p + T (snocEuclid d (y₀ + z) (u (y₀ + z))) := by
    intro z
    simp only [q, u', add_assoc, ← map_add, ← snocEuclid_add, add_sub_cancel]
  have hfderiv_eq : fderiv ℝ u' = fun z => fderiv ℝ u (y₀ + z) := by
    ext z v
    simp [u', fderiv_shift]
  have hfderiv2_eq : fderiv ℝ (fderiv ℝ u') 0 = fderiv ℝ (fderiv ℝ u) y₀ := by
    rw [hfderiv_eq, fderiv_comp_add_left, add_zero]
  have hchart' : IsC11GraphChart d S q T U' δ' u' := by
    refine ⟨?_, ?_, hδ', ?_, ⟨L, ?_⟩, ?_, ?_⟩
    · refine hUopen.inter (isOpen_ball.preimage ?_)
      exact (continuous_initEuclid d).comp (T.symm.continuous.comp (continuous_id.sub continuous_const))
    · refine ⟨hqSU.2, ?_⟩
      simp [mem_ball, initEuclid_zero, hδ']
    · intro z hz
      have h1 : DifferentiableAt ℝ u (y₀ + z) := hdiff _ (hadd_mem z hz)
      have h2 : DifferentiableAt ℝ (fun w : E d => y₀ + w) z :=
        (differentiableAt_const y₀).add differentiableAt_id
      exact (h1.comp z h2).sub (differentiableAt_const (u y₀))
    · rw [hfderiv_eq]
      intro z₁ hz₁ z₂ hz₂
      have h := hLip (hadd_mem z₁ hz₁) (hadd_mem z₂ hz₂)
      simpa [edist_dist, dist_eq_norm, add_sub_add_left_eq_sub] using h
    · simp [u']
    · ext x
      constructor
      · rintro ⟨hxS, hxU, hxball⟩
        have hxSU : x ∈ S ∩ U := ⟨hxS, hxU⟩
        rw [hSU] at hxSU
        rcases hxSU with ⟨y, hy, rfl⟩
        refine ⟨y - y₀, ?_, ?_⟩
        · have hsub : p + T (snocEuclid d y (u y)) - q =
              T (snocEuclid d (y - y₀) (u y - u y₀)) := by
            simp only [q, add_sub_add_left_eq_sub, ← map_sub, ← snocEuclid_sub]
          have hinit : initEuclid d (T.symm (p + T (snocEuclid d y (u y)) - q)) = y - y₀ := by
            rw [hsub, LinearIsometryEquiv.symm_apply_apply, initEuclid_snocEuclid]
          rw [mem_preimage] at hxball
          dsimp only at hxball
          rw [hinit] at hxball
          exact hxball
        · dsimp only
          rw [hgraph_eq, add_sub_cancel]
      · rintro ⟨z, hz, rfl⟩
        have hxSU : q + T (snocEuclid d z (u' z)) ∈ S ∩ U := by
          rw [hSU, hgraph_eq]
          exact ⟨y₀ + z, hadd_mem z hz, rfl⟩
        refine ⟨hxSU.1, hxSU.2, ?_⟩
        simp [mem_preimage, initEuclid_snocEuclid, hz]
  have hG_eq : firstFundamentalForm d u' 0 = firstFundamentalForm d u y₀ := by
    simp [firstFundamentalForm, hfderiv_eq]
  have hH_eq : hessianMatrix d u' 0 = hessianMatrix d u y₀ := by
    simp [hessianMatrix, hfderiv2_eq]
  have hII_eq : secondFundamentalForm d u' 0 = secondFundamentalForm d u y₀ := by
    rw [secondFundamentalForm, secondFundamentalForm, hH_eq, hfderiv_eq]
    simp only [add_zero]
  have hK_eq : gaussCurvature d u' 0 = gaussCurvature d u y₀ := by
    rw [gaussCurvature, gaussCurvature, shapeOperator, shapeOperator, hG_eq, hII_eq]
  refine ⟨hqSU.1, hchart', ?_, hG_eq, hH_eq, hII_eq, hK_eq⟩
  intro h2
  rw [hfderiv_eq]
  have hcomp : (fun z : E d => fderiv ℝ u (y₀ + z)) =
      (fderiv ℝ u) ∘ (fun z : E d => y₀ + z) := rfl
  rw [hcomp]
  refine DifferentiableAt.comp 0 ?_ ((differentiableAt_const y₀).add differentiableAt_id)
  simpa using h2

/-! ### Lipschitz maps send Lebesgue null sets to Lebesgue null sets -/

private lemma lipschitzOnWith_addHaar_image_eq_zero {d : ℕ} {L : ℝ≥0}
    {f : E d → E d} {s : Set (E d)}
    (hf : LipschitzOnWith L f s) (hs : volume s = 0) :
    volume (f '' s) = 0 := by
  rw [← nonpos_iff_eq_zero]
  set M : ℝ≥0∞ := ENNReal.ofReal ((L : ℝ) ^ Module.finrank ℝ (E d))
  have hball : ∀ x ∈ s, ∀ r : ℝ, 0 ≤ r →
      volume (f '' (s ∩ closedBall x r)) ≤ M * volume (closedBall x r) := by
    intro x hx r hr
    have hsub : f '' (s ∩ closedBall x r) ⊆ closedBall (f x) ((L : ℝ) * r) := by
      rintro y ⟨z, ⟨hzs, hzr⟩, rfl⟩
      rw [mem_closedBall] at hzr ⊢
      calc dist (f z) (f x) ≤ L * dist z x := hf.dist_le_mul z hzs x hx
        _ ≤ L * r := by gcongr
    calc volume (f '' (s ∩ closedBall x r))
        ≤ volume (closedBall (f x) ((L : ℝ) * r)) := measure_mono hsub
      _ = ENNReal.ofReal (((L : ℝ) * r) ^ Module.finrank ℝ (E d)) *
            volume (closedBall (0 : E d) 1) := by
          rw [Measure.addHaar_closedBall' volume (f x) (mul_nonneg L.coe_nonneg hr)]
      _ = M * volume (closedBall x r) := by
          rw [Measure.addHaar_closedBall' volume x hr, mul_pow,
            ENNReal.ofReal_mul (pow_nonneg L.coe_nonneg _), mul_assoc]
  have hJ : ∀ᶠ a in 𝓝[>] (0 : ℝ≥0∞), volume (f '' s) ≤ M * a := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [mem_Ioi] at ha
    obtain ⟨t, r, t_count, ts, rpos, st, μt⟩ :=
      Besicovitch.exists_closedBall_covering_tsum_measure_le volume ha.ne' (fun _ => Ioi 0) s
        fun x _ δ δpos => ⟨δ / 2, by simp [half_pos δpos, δpos]⟩
    have : Encodable t := t_count.toEncodable
    calc volume (f '' s)
        ≤ volume (⋃ x : t, f '' (s ∩ closedBall (x : E d) (r x))) := by
          rw [biUnion_eq_iUnion] at st
          apply measure_mono
          rw [← image_iUnion, ← inter_iUnion]
          exact Set.image_mono (subset_inter Subset.rfl st)
      _ ≤ ∑' x : t, volume (f '' (s ∩ closedBall (x : E d) (r x))) := measure_iUnion_le _
      _ ≤ ∑' x : t, M * volume (closedBall (x : E d) (r x)) :=
          ENNReal.tsum_le_tsum fun x => hball (x : E d) (ts x.2) (r x) (rpos x x.2).le
      _ ≤ M * a := by
          rw [ENNReal.tsum_mul_left]
          rw [hs, zero_add] at μt
          gcongr
  have hL : Tendsto (fun a : ℝ≥0∞ => M * a) (𝓝[>] 0) (𝓝 (M * 0)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ENNReal.Tendsto.const_mul tendsto_id (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hL
  exact ge_of_tendsto hL hJ

/-! ### Second derivative test for a local maximum -/

private lemma second_deriv_nonpos_of_isLocalMax {h h' : ℝ → ℝ} {h'' : ℝ}
    (hmax : IsLocalMax h 0)
    (hderiv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt h (h' t) t)
    (hderiv2 : HasDerivAt h' h'' 0) :
    h'' ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have hh'0 : h' 0 = 0 := hmax.hasDerivAt_eq_zero (hderiv.self_of_nhds)
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (h' t - h' 0)) (𝓝[≠] 0) (𝓝 h'') := by
    rw [hasDerivAt_iff_tendsto_slope] at hderiv2
    refine hderiv2.congr fun t => ?_
    simp [slope_def_field, div_eq_inv_mul]
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * h' t := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * (h' t - h' 0) :=
      (tendsto_order.1 hslope).1 0 hpos
    filter_upwards [nhdsWithin_mono 0 (fun t (ht : 0 < t) => ne_of_gt ht) h1] with t ht
    simpa [hh'0] using ht
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ),
      h t ≤ h 0 ∧ HasDerivAt h (h' t) t :=
    hmax.and hderiv
  rcases Metric.mem_nhds_iff.1 hall with ⟨η₁, hη₁, hη₁_prop⟩
  rcases Metric.mem_nhdsWithin_iff.1 hpos_ev with ⟨η₂, hη₂, hη₂_prop⟩
  set η := min (η₁ / 2) (η₂ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₁) (half_pos hη₂)
  have hη_lt1 : η < η₁ := (min_le_left _ _).trans_lt (half_lt_self hη₁)
  have hη_lt2 : η < η₂ := (min_le_right _ _).trans_lt (half_lt_self hη₂)
  have hcont : ContinuousOn h (Icc 0 η) := by
    intro t ht
    have ht1 : t ∈ ball (0 : ℝ) η₁ := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hη_lt1
    exact (hη₁_prop ht1).2.continuousAt.continuousWithinAt
  have hdiff_open : ∀ t ∈ Ioo 0 η, HasDerivAt h (h' t) t := by
    intro t ht
    have ht1 : t ∈ ball (0 : ℝ) η₁ := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
      exact ht.2.trans hη_lt1
    exact (hη₁_prop ht1).2
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope h h' hη_pos hcont hdiff_open
  have hc_pos : 0 < h' c := by
    have hc2 : c ∈ ball (0 : ℝ) η₂ ∩ Ioi 0 := by
      refine ⟨?_, hc.1⟩
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hc.1.le]
      exact hc.2.trans hη_lt2
    have hinv : 0 < c⁻¹ * h' c := hη₂_prop hc2
    have hc0 : 0 < c := hc.1
    nlinarith [mul_inv_cancel₀ hc0.ne', mul_pos hc0 hinv]
  have hη_le : h η ≤ h 0 := by
    have hη_mem : η ∈ ball (0 : ℝ) η₁ := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hη_pos.le]
      exact hη_lt1
    exact (hη₁_prop hη_mem).1
  have hquot_nonpos : (h η - h 0) / (η - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hη_le) (by linarith)
  linarith

/-! ### Linear algebra lemmas for the fundamental forms and Gauss curvature -/

private lemma firstFundamentalForm_posDef {d : ℕ} (u : E d → ℝ) (y : E d) :
    (firstFundamentalForm d u y).PosDef := by
  let g : Fin d → ℝ := fun i => fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))
  have hH : (firstFundamentalForm d u y).IsHermitian := by
    ext i j
    simp [firstFundamentalForm, Matrix.conjTranspose_apply, eq_comm, mul_comm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx => ?_⟩
  have hsum : star x ⬝ᵥ (firstFundamentalForm d u y *ᵥ x) =
      (∑ i : Fin d, (x i) ^ 2) + (∑ i : Fin d, g i * x i) ^ 2 := by
    calc star x ⬝ᵥ (firstFundamentalForm d u y *ᵥ x)
        = ∑ i : Fin d, x i * ∑ j : Fin d,
            ((if i = j then (1 : ℝ) else 0) * x j + g i * g j * x j) := by
          simp only [dotProduct, Matrix.mulVec, firstFundamentalForm, Matrix.of_apply,
            star_trivial, Pi.star_apply, add_mul, g]
      _ = (∑ i : Fin d, x i * ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * x j) +
          (∑ i : Fin d, x i * ∑ j : Fin d, g i * g j * x j) := by
          simp only [Finset.sum_add_distrib, mul_add]
      _ = (∑ i : Fin d, (x i) ^ 2) + (∑ i : Fin d, g i * x i) ^ 2 := by
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp [sq]
          · rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
  rw [hsum]
  have hx_ex : ∃ i : Fin d, x i ≠ 0 := by
    by_contra h
    exact hx (funext fun i => not_ne_iff.1 (not_exists.1 h i))
  rcases hx_ex with ⟨i₀, hi₀⟩
  have hsq_pos : 0 < ∑ i : Fin d, (x i) ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  linarith [sq_nonneg (∑ i : Fin d, g i * x i)]

private lemma gaussCurvature_pos_of_secondFundamentalForm_posDef {d : ℕ}
    (u : E d → ℝ) (y : E d) (hII : (secondFundamentalForm d u y).PosDef) :
    0 < gaussCurvature d u y := by
  have hG_pos : 0 < (firstFundamentalForm d u y).det :=
    (firstFundamentalForm_posDef u y).det_pos
  have hII_pos : 0 < (secondFundamentalForm d u y).det := hII.det_pos
  simp only [gaussCurvature, shapeOperator, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_pos (inv_pos.2 hG_pos) hII_pos

/-! ### Main proof -/

private lemma exists_positive_gauss_curvature :
    ∀ (d : ℕ), 0 < d →
    ∀ (S : Set (E (d + 1))),
      IsCompact S → IsConnected S → IsC11Hypersurface d S →
      ∃ (q : E (d + 1)), q ∈ S ∧
        ∃ (T : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1)) (U : Set (E (d + 1))) (δ : ℝ) (u : E d → ℝ),
          IsC11GraphChart d S q T U δ u ∧
          DifferentiableAt ℝ (fderiv ℝ u) 0 ∧
          (secondFundamentalForm d u 0).PosDef ∧
          0 < gaussCurvature d u 0 := by
  intro d hd S hcomp hconn hS
  -- Step 1: Pick a point `x₀ ∈ S` maximizing `‖x‖`, and show `‖x₀‖ > 0`.
  obtain ⟨x₀, hx₀S, hx₀max⟩ :=
    hcomp.exists_isMaxOn hconn.nonempty continuous_norm.continuousOn
  have hx₀_pos : 0 < ‖x₀‖ := by
    by_contra hle
    have hx₀_zero : x₀ = 0 := by
      have : ‖x₀‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg x₀)
      exact norm_eq_zero.1 this
    obtain ⟨T, U, δ, u, _, _, hδ, _, _, _, hSU⟩ := hS x₀ hx₀S
    let i₀ : Fin d := ⟨0, hd⟩
    let y : E d := EuclideanSpace.single i₀ (δ / 2)
    have hy_norm : ‖y‖ = δ / 2 := by
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    have hy_ball : y ∈ ball (0 : E d) δ := by
      rw [mem_ball, dist_zero_right, hy_norm]
      linarith
    have hxS : x₀ + T (snocEuclid d y (u y)) ∈ S := by
      have hmem : x₀ + T (snocEuclid d y (u y)) ∈ S ∩ U := by
        rw [hSU]
        exact ⟨y, hy_ball, rfl⟩
      exact hmem.1
    have hx_le : ‖x₀ + T (snocEuclid d y (u y))‖ ≤ 0 := by
      simpa [hx₀_zero] using hx₀max hxS
    have hx_zero : x₀ + T (snocEuclid d y (u y)) = 0 :=
      norm_eq_zero.1 (le_antisymm hx_le (norm_nonneg _))
    rw [hx₀_zero, zero_add] at hx_zero
    have hsnoc_zero : snocEuclid d y (u y) = 0 := T.injective (by simpa using hx_zero)
    have hy_zero : y = 0 := by
      have hinit := congrArg (initEuclid d) hsnoc_zero
      rw [initEuclid_snocEuclid, initEuclid_zero] at hinit
      exact hinit
    have : (0 : ℝ) = δ / 2 := by simpa [hy_zero] using hy_norm
    linarith
  -- Step 2: Take a `C^{1,1}` chart at `x₀`, orient its vertical axis so `wlast > 0`,
  -- and derive the exact quadratic upper bound on `u(y) - Du(0)(y)`.
  obtain ⟨T₀, U₀, δ₀, u₀, hc₀⟩ := hS x₀ hx₀S
  have hchart_step : ∃ (T : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1)) (U : Set (E (d + 1))) (δ : ℝ)
      (u : E d → ℝ),
      IsC11GraphChart d S x₀ T U δ u ∧
      0 < lastEuclid d (T.symm x₀) ∧
      ∀ y ∈ ball (0 : E d) δ,
        u y - fderiv ℝ u 0 y ≤ -(‖y‖ ^ 2) / (2 * lastEuclid d (T.symm x₀)) := by
    have htang : ∀ (T : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1)) (U : Set (E (d + 1))) (δ : ℝ) (u : E d → ℝ),
        IsC11GraphChart d S x₀ T U δ u →
        (∀ v : E d, ⟪initEuclid d (T.symm x₀), v⟫ =
          -lastEuclid d (T.symm x₀) * fderiv ℝ u 0 v) ∧
        (∀ y ∈ ball (0 : E d) δ,
          2 * ⟪initEuclid d (T.symm x₀), y⟫ + ‖y‖ ^ 2 +
            2 * lastEuclid d (T.symm x₀) * u y + (u y) ^ 2 ≤ 0) := by
      intro T U δ u ⟨_, _, hδ, hdiff, _, hu0, hSU⟩
      set w := T.symm x₀
      set w' := initEuclid d w
      set wlast := lastEuclid d w
      have hw_norm : ‖w'‖ ^ 2 + wlast ^ 2 = ‖x₀‖ ^ 2 := by
        rw [← norm_sq_snocEuclid, snocEuclid_init_last]
        simp [w]
      have hquad : ∀ y ∈ ball (0 : E d) δ,
          2 * ⟪w', y⟫ + ‖y‖ ^ 2 + 2 * wlast * u y + (u y) ^ 2 ≤ 0 := by
        intro y hy
        have hxS : x₀ + T (snocEuclid d y (u y)) ∈ S := by
          have : x₀ + T (snocEuclid d y (u y)) ∈ S ∩ U := by
            rw [hSU]
            exact ⟨y, hy, rfl⟩
          exact this.1
        have hle : ‖x₀ + T (snocEuclid d y (u y))‖ ^ 2 ≤ ‖x₀‖ ^ 2 := by
          have h1 : ‖x₀ + T (snocEuclid d y (u y))‖ ≤ ‖x₀‖ := hx₀max hxS
          nlinarith [norm_nonneg (x₀ + T (snocEuclid d y (u y))), norm_nonneg x₀]
        have hrewrite : x₀ + T (snocEuclid d y (u y)) =
            T (snocEuclid d (w' + y) (wlast + u y)) := by
          rw [snocEuclid_add, snocEuclid_init_last, map_add]
          simp [w]
        rw [hrewrite, T.norm_map, norm_sq_snocEuclid, norm_add_sq_real] at hle
        linarith
      refine ⟨?_, hquad⟩
      let ψ : E d → ℝ := fun y =>
        2 * ⟪w', y⟫ + ‖y‖ ^ 2 + 2 * wlast * u y + (u y) ^ 2
      have hψ_max : IsLocalMax ψ 0 := by
        refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun y hy => ?_
        have hψ0 : ψ 0 = 0 := by simp [ψ, hu0]
        rw [hψ0]
        exact hquad y hy
      have hu_diff0 : HasFDerivAt u (fderiv ℝ u 0) 0 :=
        (hdiff 0 (mem_ball_self hδ)).hasFDerivAt
      have h1 : HasFDerivAt (fun y : E d => 2 * ⟪w', y⟫) ((2 : ℝ) • innerSL ℝ w') 0 :=
        (innerSL ℝ w').hasFDerivAt.const_mul 2
      have h2 : HasFDerivAt (fun y : E d => ‖y‖ ^ 2) (0 : E d →L[ℝ] ℝ) 0 := by
        have heq : (fun y : E d => ‖y‖ ^ 2) = fun y => ⟪y, y⟫ :=
          funext fun y => (real_inner_self_eq_norm_sq y).symm
        rw [heq]
        have hi := (hasFDerivAt_id (0 : E d)).inner ℝ (hasFDerivAt_id (0 : E d))
        have hzero_clm :
            (fderivInnerCLM ℝ ((0 : E d), (0 : E d))).comp
              ((ContinuousLinearMap.id ℝ (E d)).prod (ContinuousLinearMap.id ℝ (E d))) = 0 := by
          ext v
          simp
        dsimp only [id_eq] at hi
        rwa [hzero_clm] at hi
      have h3 : HasFDerivAt (fun y : E d => 2 * wlast * u y) ((2 * wlast) • fderiv ℝ u 0) 0 :=
        hu_diff0.const_mul (2 * wlast)
      have h4 : HasFDerivAt (fun y : E d => (u y) ^ 2) (0 : E d →L[ℝ] ℝ) 0 := by
        have hsq := hu_diff0.pow 2
        simpa [hu0] using hsq
      have hψ_deriv : HasFDerivAt ψ
          ((2 : ℝ) • innerSL ℝ w' + 0 + (2 * wlast) • fderiv ℝ u 0 + 0) 0 :=
        ((h1.add h2).add h3).add h4
      have hzero := hψ_max.hasFDerivAt_eq_zero hψ_deriv
      intro v
      have hv := congrArg (fun L : E d →L[ℝ] ℝ => L v) hzero
      simp only [add_apply, smul_apply, zero_apply, innerSL_apply_apply, smul_eq_mul, add_zero] at hv
      linarith
    have hwlast_ne : lastEuclid d (T₀.symm x₀) ≠ 0 := by
      intro hz
      have h1 := (htang T₀ U₀ δ₀ u₀ hc₀).1
      have hw'_zero : initEuclid d (T₀.symm x₀) = 0 := by
        have hinner := h1 (initEuclid d (T₀.symm x₀))
        rw [hz, neg_zero, zero_mul, real_inner_self_eq_norm_sq] at hinner
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hinner)
      have hw_zero : T₀.symm x₀ = 0 := by
        rw [← snocEuclid_init_last d (T₀.symm x₀), hw'_zero, hz, snocEuclid_zero]
      have : ‖x₀‖ = 0 := by
        have := congrArg norm hw_zero
        simpa using this
      linarith
    rcases lt_or_gt_of_ne hwlast_ne with hlt | hgt
    · refine ⟨(flipLastEquiv d).trans T₀, U₀, δ₀, -u₀, chart_flipLast hc₀, ?_, ?_⟩
      · have hsymm : ((flipLastEquiv d).trans T₀).symm x₀ = flipLastEquiv d (T₀.symm x₀) := rfl
        have hlast : lastEuclid d (flipLastEquiv d (T₀.symm x₀)) = -lastEuclid d (T₀.symm x₀) := by
          change lastEuclid d (snocEuclid d (initEuclid d (T₀.symm x₀))
            (-lastEuclid d (T₀.symm x₀))) = _
          rw [lastEuclid_snocEuclid]
        rw [hsymm, hlast]
        linarith
      · have hc1 := chart_flipLast hc₀
        obtain ⟨h1, h2⟩ := htang _ _ _ _ hc1
        have hpos : 0 < lastEuclid d (((flipLastEquiv d).trans T₀).symm x₀) := by
          have hsymm : ((flipLastEquiv d).trans T₀).symm x₀ = flipLastEquiv d (T₀.symm x₀) := rfl
          have hlast : lastEuclid d (flipLastEquiv d (T₀.symm x₀)) = -lastEuclid d (T₀.symm x₀) := by
            change lastEuclid d (snocEuclid d (initEuclid d (T₀.symm x₀))
              (-lastEuclid d (T₀.symm x₀))) = _
            rw [lastEuclid_snocEuclid]
          rw [hsymm, hlast]
          linarith
        intro y hy
        have hq := h2 y hy
        rw [h1 y] at hq
        rw [le_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg ((-u₀) y)]
    · refine ⟨T₀, U₀, δ₀, u₀, hc₀, hgt, ?_⟩
      obtain ⟨h1, h2⟩ := htang T₀ U₀ δ₀ u₀ hc₀
      intro y hy
      have hq := h2 y hy
      rw [h1 y] at hq
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (u₀ y)]
  obtain ⟨T, U, δ, u, hc, hwlast_pos, hubound⟩ := hchart_step
  rcases hc with ⟨hUopen, hx₀U, hδ, hdiff, ⟨L, hLip⟩, hu0, hSU⟩
  have hc_full : IsC11GraphChart d S x₀ T U δ u :=
    ⟨hUopen, hx₀U, hδ, hdiff, ⟨L, hLip⟩, hu0, hSU⟩
  -- Step 3: Set up the tilted maximizer contact set `K` and the negative gradient map `G`.
  set wlast := lastEuclid d (T.symm x₀)
  set ρ : ℝ := δ / 2
  have hρ_pos : 0 < ρ := half_pos hδ
  have hclosed_sub : closedBall (0 : E d) ρ ⊆ ball (0 : E d) δ := by
    intro y hy
    rw [mem_closedBall, dist_zero_right] at hy
    rw [mem_ball, dist_zero_right]
    have hρ_def : ρ = δ / 2 := rfl
    linarith
  have hball_sub : ball (0 : E d) ρ ⊆ ball (0 : E d) δ :=
    ball_subset_closedBall.trans hclosed_sub
  let uTilde : E d → ℝ := fun y => u y - fderiv ℝ u 0 y
  let toDual := InnerProductSpace.toDual ℝ (E d)
  let G : E d → E d := fun y => -toDual.symm (fderiv ℝ u y)
  have hG_inner : ∀ y v : E d, ⟪G y, v⟫ = -fderiv ℝ u y v := by
    intro y v
    simp [G, toDual, inner_neg_left, InnerProductSpace.toDual_symm_apply]
  let K : Set (E d) := {y ∈ ball (0 : E d) ρ |
    ∃ p : E d, IsMaxOn (fun z => uTilde z + ⟪p, z⟫) (closedBall (0 : E d) ρ) y}
  -- Step 4: `G '' K` contains an open ball of radius `r₀ = ρ / (2 * wlast) > 0`.
  set r₀ : ℝ := ρ / (2 * wlast)
  have hr₀_pos : 0 < r₀ := div_pos hρ_pos (by linarith)
  set center : E d := -toDual.symm (fderiv ℝ u 0)
  have hball_in_image : ball center r₀ ⊆ G '' K := by
    intro q hq
    set p : E d := q - center
    have hp_norm : ‖p‖ < r₀ := by
      simpa [p, mem_ball, dist_eq_norm] using hq
    let gp : E d → ℝ := fun z => uTilde z + ⟪p, z⟫
    have hgp_cont : ContinuousOn gp (closedBall (0 : E d) ρ) := by
      have hu_cont : ContinuousOn u (closedBall (0 : E d) ρ) := fun z hz =>
        (hdiff z (hclosed_sub hz)).continuousAt.continuousWithinAt
      have hlin : Continuous (fun z : E d => -fderiv ℝ u 0 z + ⟪p, z⟫) :=
        (fderiv ℝ u 0).continuous.neg.add (innerSL ℝ p).continuous
      have hEq : gp = fun z => u z + (-fderiv ℝ u 0 z + ⟪p, z⟫) := by
        ext z; simp [gp, uTilde, sub_eq_add_neg, add_assoc]
      rw [hEq]
      exact hu_cont.add hlin.continuousOn
    have hne : (closedBall (0 : E d) ρ).Nonempty := ⟨0, mem_closedBall_self hρ_pos.le⟩
    obtain ⟨yp, hyp_mem, hyp_max⟩ :=
      (isCompact_closedBall (0 : E d) ρ).exists_isMaxOn hne hgp_cont
    have hyp_norm_lt : ‖yp‖ < ρ := by
      have hle : ‖yp‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hyp_mem
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have h0_le : gp 0 ≤ gp yp := hyp_max (mem_closedBall_self hρ_pos.le)
        have hgp0 : gp 0 = 0 := by simp [gp, uTilde, hu0]
        have hu_le : uTilde yp ≤ -(‖yp‖ ^ 2) / (2 * wlast) := hubound yp (hclosed_sub hyp_mem)
        have hcs : ⟪p, yp⟫ ≤ ‖p‖ * ‖yp‖ := real_inner_le_norm p yp
        have hgp_neg : gp yp < 0 := by
          have h1 : ‖p‖ * ρ < ρ ^ 2 / (2 * wlast) := by
            have : ‖p‖ < ρ / (2 * wlast) := hp_norm
            have hmul := mul_lt_mul_of_pos_right this hρ_pos
            simpa [div_mul_eq_mul_div, sq] using hmul
          have h2 : gp yp ≤ -(ρ ^ 2) / (2 * wlast) + ‖p‖ * ρ := by
            dsimp only [gp]
            rw [heq] at hu_le hcs
            linarith
          rw [neg_div] at h2
          linarith
        linarith
    have hyp_ball : yp ∈ ball (0 : E d) ρ := by
      simpa [mem_ball, dist_zero_right] using hyp_norm_lt
    have hyp_K : yp ∈ K := ⟨hyp_ball, p, hyp_max⟩
    have hyp_locmax : IsLocalMax gp yp :=
      Filter.eventually_of_mem
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hyp_ball) ball_subset_closedBall)
        fun z hz => hyp_max hz
    have hgp_deriv : HasFDerivAt gp (fderiv ℝ u yp - fderiv ℝ u 0 + innerSL ℝ p) yp := by
      have h1 : HasFDerivAt u (fderiv ℝ u yp) yp := (hdiff yp (hball_sub hyp_ball)).hasFDerivAt
      have h2 : HasFDerivAt (fderiv ℝ u 0) (fderiv ℝ u 0) yp := (fderiv ℝ u 0).hasFDerivAt
      have h3 : HasFDerivAt (innerSL ℝ p) (innerSL ℝ p) yp := (innerSL ℝ p).hasFDerivAt
      exact (h1.sub h2).add h3
    have hzero := hyp_locmax.hasFDerivAt_eq_zero hgp_deriv
    have hGyp : G yp = q := by
      apply ext_inner_right ℝ
      intro v
      have hv := congrArg (fun M : E d →L[ℝ] ℝ => M v) hzero
      simp only [add_apply, sub_apply, zero_apply, innerSL_apply_apply] at hv
      have hcenter : ⟪center, v⟫ = -fderiv ℝ u 0 v := by
        simp [center, toDual, inner_neg_left, InnerProductSpace.toDual_symm_apply]
      have hq_inner : ⟪q, v⟫ = ⟪p, v⟫ + ⟪center, v⟫ := by
        have : q = p + center := by simp [p]
        rw [this, inner_add_left]
      rw [hG_inner, hq_inner, hcenter]
      linarith
    exact ⟨yp, hyp_K, hGyp⟩
  -- Step 5: Rademacher + Lipschitz null-image + Sard's lemma yield `y₀ ∈ K` where `G` is
  -- differentiable with nonzero Jacobian determinant.
  have hG_Lip : LipschitzOnWith L G (ball (0 : E d) δ) := by
    intro y₁ hy₁ y₂ hy₂
    have h1 := hLip hy₁ hy₂
    simpa [G, edist_neg_neg, toDual.symm.isometry.edist_eq] using h1
  let K_nd : Set (E d) := {y ∈ K | ¬DifferentiableAt ℝ G y}
  let K_zero : Set (E d) := {y ∈ K | DifferentiableAt ℝ G y ∧ (fderiv ℝ G y).det = 0}
  let K_pos : Set (E d) := {y ∈ K | DifferentiableAt ℝ G y ∧ (fderiv ℝ G y).det ≠ 0}
  have hK_nd_null : volume K_nd = 0 := by
    have hae := hG_Lip.ae_differentiableWithinAt_of_mem (μ := volume)
    have hsub : K_nd ⊆ {y : E d | ¬(y ∈ ball (0 : E d) δ →
        DifferentiableWithinAt ℝ G (ball (0 : E d) δ) y)} := by
      intro y ⟨⟨hyρ, _⟩, hnd⟩ h
      have hyδ : y ∈ ball (0 : E d) δ := hball_sub hyρ
      exact hnd ((h hyδ).differentiableAt (isOpen_ball.mem_nhds hyδ))
    exact measure_mono_null hsub (ae_iff.1 hae)
  have hGK_nd_null : volume (G '' K_nd) = 0 :=
    lipschitzOnWith_addHaar_image_eq_zero
      (hG_Lip.mono fun y hy => hball_sub hy.1.1) hK_nd_null
  have hGK_zero_null : volume (G '' K_zero) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun y hy => hy.2.1.hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => hy.2.2)
  have hK_pos_ne : K_pos.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcover : K ⊆ K_nd ∪ K_zero := by
      intro y hy
      by_cases hdG : DifferentiableAt ℝ G y
      · right
        refine ⟨hy, hdG, ?_⟩
        by_contra hdet
        have : y ∈ K_pos := ⟨hy, hdG, hdet⟩
        rw [hempty] at this
        exact this
      · left
        exact ⟨hy, hdG⟩
    have hvol_le : volume (ball center r₀) ≤ 0 := by
      calc volume (ball center r₀)
          ≤ volume (G '' K) := measure_mono hball_in_image
        _ ≤ volume (G '' (K_nd ∪ K_zero)) := measure_mono (Set.image_mono hcover)
        _ = volume (G '' K_nd ∪ G '' K_zero) := by rw [Set.image_union]
        _ ≤ volume (G '' K_nd) + volume (G '' K_zero) := measure_union_le _ _
        _ = 0 := by rw [hGK_nd_null, hGK_zero_null, add_zero]
    have hvol_pos : 0 < volume (ball center r₀) := measure_ball_pos volume center hr₀_pos
    exact not_lt_of_ge hvol_le hvol_pos
  obtain ⟨y₀, ⟨⟨hy₀_ball, p₀, hp₀_max⟩, hG_diff, hG_det⟩⟩ := hK_pos_ne
  have hy₀_δ : y₀ ∈ ball (0 : E d) δ := hball_sub hy₀_ball
  -- Step 6: Deduce that `fderiv ℝ u` is differentiable at `y₀`, `-H` is symmetric positive
  -- semidefinite with nonzero determinant, hence positive definite.
  have hfu_eq : fderiv ℝ u = fun y => -toDual (G y) := by
    ext y v
    simp [G, toDual]
  have hfu_diff : DifferentiableAt ℝ (fderiv ℝ u) y₀ := by
    rw [hfu_eq]
    exact (toDual.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp y₀ hG_diff).neg
  have hsymm : ∀ v w : E d,
      fderiv ℝ (fderiv ℝ u) y₀ v w = fderiv ℝ (fderiv ℝ u) y₀ w v := by
    refine second_derivative_symmetric_of_eventually (f := u) ?_ hfu_diff.hasFDerivAt
    exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hy₀_δ) fun y hy =>
      (hdiff y hy).hasFDerivAt
  have hH_nonpos : ∀ v : E d, fderiv ℝ (fderiv ℝ u) y₀ v v ≤ 0 := by
    intro v
    let gp : E d → ℝ := fun z => uTilde z + ⟪p₀, z⟫
    let h : ℝ → ℝ := fun t => gp (y₀ + t • v)
    let h' : ℝ → ℝ := fun t => fderiv ℝ u (y₀ + t • v) v - fderiv ℝ u 0 v + ⟪p₀, v⟫
    have hmax : IsLocalMax h 0 := by
      have hgp_loc : IsLocalMax gp y₀ :=
        Filter.eventually_of_mem
          (Filter.mem_of_superset (isOpen_ball.mem_nhds hy₀_ball) ball_subset_closedBall)
          fun z hz => hp₀_max hz
      have hcont : Continuous (fun t : ℝ => y₀ + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hlim : Tendsto (fun t : ℝ => y₀ + t • v) (𝓝 (0 : ℝ)) (𝓝 y₀) := by
        simpa using hcont.tendsto (0 : ℝ)
      filter_upwards [hlim hgp_loc] with t ht
      simpa [h] using ht
    have hderiv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt h (h' t) t := by
      have hcont : Continuous (fun t : ℝ => y₀ + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hlim : Tendsto (fun t : ℝ => y₀ + t • v) (𝓝 (0 : ℝ)) (𝓝 y₀) := by
        simpa using hcont.tendsto (0 : ℝ)
      filter_upwards [hlim (isOpen_ball.mem_nhds hy₀_δ)] with t ht
      have hgp_d : HasFDerivAt gp (fderiv ℝ u (y₀ + t • v) - fderiv ℝ u 0 + innerSL ℝ p₀)
          (y₀ + t • v) :=
        (((hdiff _ ht).hasFDerivAt).sub (fderiv ℝ u 0).hasFDerivAt).add (innerSL ℝ p₀).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => y₀ + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add y₀
      have hcomp : HasDerivAt (gp ∘ fun s : ℝ => y₀ + s • v)
          ((fderiv ℝ u (y₀ + t • v) - fderiv ℝ u 0 + innerSL ℝ p₀) v) t :=
        hgp_d.comp_hasDerivAt t hline
      exact hcomp
    have hderiv2 : HasDerivAt h' (fderiv ℝ (fderiv ℝ u) y₀ v v) 0 := by
      have hline : HasDerivAt (fun s : ℝ => y₀ + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀
      have hfu_d : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) y₀) (y₀ + (0 : ℝ) • v) := by
        simpa using hfu_diff.hasFDerivAt
      have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ u (y₀ + t • v))
          (fderiv ℝ (fderiv ℝ u) y₀ v) 0 :=
        hfu_d.comp_hasDerivAt 0 hline
      have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ u (y₀ + t • v) v)
          (fderiv ℝ (fderiv ℝ u) y₀ v v) 0 :=
        (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h1
      simp only [h', hasDerivAt_add_const_iff, hasDerivAt_sub_const_iff]
      exact h2
    exact second_deriv_nonpos_of_isLocalMax hmax hderiv hderiv2
  let M : Matrix (Fin d) (Fin d) ℝ := -hessianMatrix d u y₀
  have hM_herm : M.IsHermitian := by
    ext i j
    simp [M, hessianMatrix, Matrix.conjTranspose_apply, hsymm]
  have hM_psd : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x => ?_
    let v : E d := ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ)
    have hquad : star x ⬝ᵥ (M *ᵥ x) = -fderiv ℝ (fderiv ℝ u) y₀ v v := by
      simp only [v, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
        M, hessianMatrix, Matrix.neg_apply, Matrix.of_apply, star_trivial, Pi.star_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hquad]
    linarith [hH_nonpos v]
  -- Relate `M.det` to `(fderiv ℝ G y₀).det`.
  have hG_fderiv_inner : ∀ v w : E d,
      ⟪fderiv ℝ G y₀ v, w⟫ = -fderiv ℝ (fderiv ℝ u) y₀ v w := by
    intro v w
    let Lneg : StrongDual ℝ (E d) →L[ℝ] E d :=
      -toDual.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hG_eq : G = Lneg ∘ fderiv ℝ u := by
      ext y i
      simp [G, Lneg]
    have hderiv_G : HasFDerivAt G (Lneg.comp (fderiv ℝ (fderiv ℝ u) y₀)) y₀ := by
      rw [hG_eq]
      exact Lneg.hasFDerivAt.comp y₀ hfu_diff.hasFDerivAt
    rw [hderiv_G.fderiv]
    simp [Lneg, toDual, inner_neg_left, InnerProductSpace.toDual_symm_apply]
  have hM_det_eq : M.det = (fderiv ℝ G y₀).det := by
    let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    have hmat : LinearMap.toMatrix b b (fderiv ℝ G y₀).toLinearMap = Mᵀ := by
      ext j i
      rw [LinearMap.toMatrix_apply]
      change (b.repr ((fderiv ℝ G y₀) (b i))) j = M i j
      have hbi : b i = EuclideanSpace.single i (1 : ℝ) :=
        EuclideanSpace.basisFun_apply (Fin d) ℝ i
      have hrepr : b.repr ((fderiv ℝ G y₀) (b i)) j =
          ⟪(fderiv ℝ G y₀) (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫ := by
        rw [hbi, EuclideanSpace.inner_single_right, one_mul]
        rfl
      rw [hrepr, hG_fderiv_inner]
      simp [M, hessianMatrix]
    have hdet : (fderiv ℝ G y₀).det = (LinearMap.toMatrix b b (fderiv ℝ G y₀).toLinearMap).det :=
      (LinearMap.det_toMatrix b (fderiv ℝ G y₀).toLinearMap).symm
    rw [hdet, hmat, Matrix.det_transpose]
  have hM_det_ne : M.det ≠ 0 := by
    rw [hM_det_eq]
    exact hG_det
  have hM_pd : M.PosDef := (hM_psd.posDef_iff_det_ne_zero).2 hM_det_ne
  let scale : ℝ := 1 / Real.sqrt (1 + ∑ k : Fin d,
    (fderiv ℝ u y₀ (EuclideanSpace.single k (1 : ℝ))) ^ 2)
  have hscale_pos : 0 < scale := by
    refine div_pos zero_lt_one (Real.sqrt_pos.2 ?_)
    have hsum_nonneg : 0 ≤ ∑ k : Fin d, (fderiv ℝ u y₀ (EuclideanSpace.single k (1 : ℝ))) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    linarith
  have hII_eq : secondFundamentalForm d u y₀ = scale • M := by
    ext i j
    simp [secondFundamentalForm, M, scale]
  have hII_pd : (secondFundamentalForm d u y₀).PosDef := by
    rw [hII_eq]
    exact hM_pd.smul hscale_pos
  have hK_pos : 0 < gaussCurvature d u y₀ :=
    gaussCurvature_pos_of_secondFundamentalForm_posDef u y₀ hII_pd
  -- Step 7: Recenter the chart at `q = x₀ + T (snocEuclid d y₀ (u y₀))`.
  obtain ⟨hqS, hchart', hdiff', _, _, hII_eq', hK_eq'⟩ := chart_recenter hc_full hy₀_δ
  refine ⟨x₀ + T (snocEuclid d y₀ (u y₀)), hqS, T, _, δ - ‖y₀‖,
    fun z => u (y₀ + z) - u y₀, hchart', hdiff' hfu_diff, ?_, ?_⟩
  · rw [hII_eq']; exact hII_pd
  · rw [hK_eq']; exact hK_pos

end MO504886Proof

theorem OMA.solution : type_of% @OMA.S_mo_504886.main :=
  MO504886Proof.exists_positive_gauss_curvature
