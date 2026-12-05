import OMAStatements.S_mo_334008

/-!
Proof of MathOverflow 334008: for any holomorphic function `f` on a polydisc `polydisc m r R`,
every Taylor coefficient `taylorCoeff m k f` is complex differentiable and analytic on
`Metric.ball (0 : ℂ) R`.

The proof proceeds by induction on `m` using a parametric Cauchy integral lemma: if `g` is
holomorphic on `U ×ˢ Metric.ball 0 r` (with `U` open in a finite-dimensional complex normed
space `E`), then `x ↦ iteratedDeriv d (fun z => g (x, z)) 0` is holomorphic on `U`, proved by
differentiating under the Cauchy integral via
`intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`.
-/

namespace OMA.P_mo_334008

open OMA.S_mo_334008

private lemma isOpen_polydisc (m : ℕ) (r R : ℝ) : IsOpen (polydisc m r R) := by
  have hEq : polydisc m r R =
      ((Set.pi Set.univ fun _ : Fin m => Metric.ball (0 : ℂ) r).preimage Prod.fst) ∩
        ((Metric.ball (0 : ℂ) R).preimage Prod.snd) := by
    ext ⟨z, w⟩
    simp [polydisc, Metric.mem_ball, dist_zero_right]
  rw [hEq]
  refine IsOpen.inter ?_ ?_
  · exact (isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball).preimage continuous_fst
  · exact Metric.isOpen_ball.preimage continuous_snd

private lemma differentiableOn_iteratedDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    {g : E × ℂ → ℂ} (hg : DifferentiableOn ℂ g (U ×ˢ Metric.ball (0 : ℂ) r))
    (d : ℕ) :
    DifferentiableOn ℂ (fun x : E => iteratedDeriv d (fun z : ℂ => g (x, z)) 0) U := by
  intro x₀ hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have hcbU : Metric.closedBall x₀ (2 * δ) ⊆ U :=
    Set.Subset.trans (Metric.closedBall_subset_ball (by dsimp only [δ]; linarith)) hball
  set ρ : ℝ := r / 2
  have hρ : 0 < ρ := by positivity
  have hcbBall : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball (by dsimp only [ρ]; linarith)
  let K : Set (E × ℂ) := Metric.closedBall x₀ (2 * δ) ×ˢ Metric.closedBall (0 : ℂ) ρ
  have hKU : K ⊆ U ×ˢ Metric.ball (0 : ℂ) r := Set.prod_mono hcbU hcbBall
  have hK_compact : IsCompact K :=
    (isCompact_closedBall x₀ (2 * δ)).prod (isCompact_closedBall (0 : ℂ) ρ)
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn (hg.continuousOn.mono hKU)
  set M : ℝ := max 0 M₀
  have hM0 : 0 ≤ M := le_max_left 0 M₀
  have hM : ∀ p ∈ K, ‖g p‖ ≤ M := fun p hp => (hM₀ p hp).trans (le_max_right 0 M₀)
  let coeff : ℂ := (d.factorial : ℂ) / (2 * Real.pi * Complex.I)
  let c : ℝ → ℂ := fun θ =>
    coeff * (circleMap 0 ρ θ * Complex.I) * (1 / (circleMap 0 ρ θ) ^ (d + 1))
  have hcoeff_ne : (2 * (Real.pi : ℂ) * Complex.I / (d.factorial : ℂ)) ≠ 0 := by
    refine div_ne_zero ?_ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hc_cont : Continuous c := by
    refine (continuous_const.mul ((continuous_circleMap 0 ρ).mul continuous_const)).mul ?_
    refine continuous_const.div ((continuous_circleMap 0 ρ).pow (d + 1)) fun θ => ?_
    refine pow_ne_zero _ (norm_pos_iff.mp ?_)
    rw [norm_circleMap_zero, abs_of_pos hρ]
    exact hρ
  have heq_on : ∀ x ∈ Metric.ball x₀ δ,
      iteratedDeriv d (fun z : ℂ => g (x, z)) 0 =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), c θ * g (x, circleMap 0 ρ θ) := by
    intro x hx
    have hxU : x ∈ U := hcbU (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx))
    have hgx : DifferentiableOn ℂ (fun z : ℂ => g (x, z)) (Metric.closedBall (0 : ℂ) ρ) := by
      refine hg.comp ((differentiableOn_const x).prodMk differentiableOn_id) ?_
      intro z hz
      exact ⟨hxU, hcbBall hz⟩
    have hci := hgx.circleIntegral_one_div_sub_center_pow_smul hρ d
    simp only [sub_zero] at hci
    have h2 : iteratedDeriv d (fun z : ℂ => g (x, z)) 0 =
        coeff * ∮ z in C(0, ρ), (1 / z ^ (d + 1)) • g (x, z) := by
      rw [hci, smul_eq_mul, ← mul_assoc]
      have hmul : coeff * (2 * (Real.pi : ℂ) * Complex.I / (d.factorial : ℂ)) = 1 := by
        dsimp only [coeff]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d),
          Real.pi_ne_zero, Complex.I_ne_zero]
      rw [hmul, one_mul]
    rw [h2, circleIntegral.eq_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hder : deriv (circleMap 0 ρ) θ = circleMap 0 ρ θ * Complex.I :=
      (hasDerivAt_circleMap 0 ρ θ).deriv
    rw [hder]
    simp only [smul_eq_mul, c]
    ring
  let F : E → ℝ → ℂ := fun x θ => c θ * g (x, circleMap 0 ρ θ)
  let F' : E → ℝ → E →L[ℂ] ℂ :=
    fun x θ => c θ • fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x
  have hF_meas : ∀ x ∈ Metric.ball x₀ δ,
      MeasureTheory.AEStronglyMeasurable (F x)
        (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    intro x hx
    have hxK : x ∈ Metric.closedBall x₀ (2 * δ) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx)
    have hcont : ContinuousOn (F x) (Set.uIcc 0 (2 * Real.pi)) := by
      refine hc_cont.continuousOn.mul ?_
      refine (hg.continuousOn.mono hKU).comp
        (continuousOn_const.prodMk (continuous_circleMap 0 ρ).continuousOn) ?_
      intro θ _
      exact ⟨hxK, circleMap_mem_closedBall 0 hρ.le θ⟩
    exact (hcont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (F x₀) MeasureTheory.volume 0 (2 * Real.pi) := by
    have hcont : ContinuousOn (F x₀) (Set.uIcc 0 (2 * Real.pi)) := by
      refine hc_cont.continuousOn.mul ?_
      refine (hg.continuousOn.mono hKU).comp
        (continuousOn_const.prodMk (continuous_circleMap 0 ρ).continuousOn) ?_
      intro θ _
      exact ⟨Metric.mem_closedBall_self (by positivity), circleMap_mem_closedBall 0 hρ.le θ⟩
    exact hcont.intervalIntegrable
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' x₀)
      (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    let b := Module.finBasis ℂ E
    let φ : Fin (Module.finrank ℂ E) → (E →L[ℂ] ℂ) := fun j =>
      (ContinuousLinearMap.proj j).comp (b.equivFunL : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ))
    have hdecomp : F' x₀ = ∑ j : Fin (Module.finrank ℂ E), fun θ => (F' x₀ θ (b j)) • φ j := by
      ext θ v
      simp only [Finset.sum_apply, FunLike.coe_sum, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, φ, ContinuousLinearMap.comp_apply]
      have hrepr : v = ∑ j : Fin (Module.finrank ℂ E), (b.equivFunL v j) • b j := by
        simp [b.equivFunL_apply]
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    rw [hdecomp]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun j _ => ?_
    refine MeasureTheory.AEStronglyMeasurable.smul_const ?_ (φ j)
    let v : E := b j
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖v‖ / (2 * δ))
    let approx : ℕ → ℝ → ℂ := fun k θ =>
      c θ * (((k + N₀ + 1 : ℕ) : ℂ) *
        (g (x₀ + (((k + N₀ + 1 : ℕ) : ℂ)⁻¹) • v, circleMap 0 ρ θ) - g (x₀, circleMap 0 ρ θ)))
    refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℕ) (f := approx) (fun k => ?_) ?_
    · have hv_mem : x₀ + (((k + N₀ + 1 : ℕ) : ℂ)⁻¹) • v ∈ Metric.closedBall x₀ (2 * δ) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
          Complex.norm_natCast]
        have hpos : (0 : ℝ) < ((k + N₀ + 1 : ℕ) : ℝ) := by positivity
        have hlt : ‖v‖ / (2 * δ) < ((k + N₀ + 1 : ℕ) : ℝ) := by
          have : (N₀ : ℝ) ≤ ((k + N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ k + N₀ + 1)
          linarith
        rw [inv_mul_eq_div, div_le_iff₀ hpos]
        rw [div_lt_iff₀ (by positivity)] at hlt
        linarith
      have hcont : ContinuousOn (approx k) (Set.uIcc 0 (2 * Real.pi)) := by
        refine hc_cont.continuousOn.mul (continuousOn_const.mul (ContinuousOn.sub ?_ ?_))
        · refine (hg.continuousOn.mono hKU).comp
            (continuousOn_const.prodMk (continuous_circleMap 0 ρ).continuousOn) ?_
          intro θ _
          exact ⟨hv_mem, circleMap_mem_closedBall 0 hρ.le θ⟩
        · refine (hg.continuousOn.mono hKU).comp
            (continuousOn_const.prodMk (continuous_circleMap 0 ρ).continuousOn) ?_
          intro θ _
          exact ⟨Metric.mem_closedBall_self (by positivity), circleMap_mem_closedBall 0 hρ.le θ⟩
      exact (hcont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards with θ
      have hgd : DifferentiableAt ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x₀ := by
        refine (hg.differentiableAt (hU.prod Metric.isOpen_ball |>.mem_nhds
          ⟨hx₀, hcbBall (circleMap_mem_closedBall 0 hρ.le θ)⟩)).comp x₀ ?_
        exact differentiableAt_id.prodMk (differentiableAt_const _)
      have hline : HasDerivAt (fun t : ℂ => g (x₀ + t • v, circleMap 0 ρ θ))
          ((fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x₀) v) 0 := by
        have hid : HasDerivAt (fun t : ℂ => x₀ + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x₀
        have hgd0 : HasFDerivAt (fun x' : E => g (x', circleMap 0 ρ θ))
            (fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x₀) (x₀ + (0 : ℂ) • v) := by
          simpa using hgd.hasFDerivAt
        simpa [Function.comp_def] using hgd0.comp_hasDerivAt 0 hid
      have htend : Filter.Tendsto (fun t : ℂ => t⁻¹ * (g (x₀ + t • v, circleMap 0 ρ θ) -
            g (x₀, circleMap 0 ρ θ))) (nhdsWithin 0 {(0 : ℂ)}ᶜ)
          (nhds ((fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x₀) v)) := by
        refine (hasDerivAt_iff_tendsto_slope.mp hline).congr (fun t => ?_)
        simp [slope_def_field, div_eq_inv_mul]
      have hseq : Filter.Tendsto (fun k : ℕ => (((k + N₀ + 1 : ℕ) : ℂ)⁻¹)) Filter.atTop
          (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
        · have hshift : Filter.Tendsto (fun k : ℕ => k + N₀ + 1) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_atTop.mpr fun m => ⟨m, fun k hk => by omega⟩
          have hreal : Filter.Tendsto (fun k : ℕ => ((k + N₀ + 1 : ℕ) : ℝ)⁻¹)
              Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hshift)
          simpa [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast] using
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
        · simp [Nat.cast_add, Nat.cast_one]
          exact_mod_cast (by omega : k + N₀ + 1 ≠ 0)
      have hlim := htend.comp hseq
      have hlim2 : Filter.Tendsto (fun k : ℕ => approx k θ) Filter.atTop
          (nhds (c θ * (fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x₀) v)) := by
        have : (fun k : ℕ => approx k θ) = fun k => c θ *
            ((((k + N₀ + 1 : ℕ) : ℂ)⁻¹)⁻¹ *
              (g (x₀ + (((k + N₀ + 1 : ℕ) : ℂ)⁻¹) • v, circleMap 0 ρ θ) - g (x₀, circleMap 0 ρ θ))) := by
          ext k
          simp [approx]
        rw [this]
        exact tendsto_const_nhds.mul (by simpa [Function.comp_def, inv_inv] using hlim)
      simpa [F', smul_eq_mul] using hlim2
  set B : ℝ := (d.factorial : ℝ) / (2 * Real.pi) * ρ⁻¹ ^ d * (M / δ)
  have hbound : ∀ᵐ (θ : ℝ) ∂MeasureTheory.volume,
      θ ∈ Set.uIoc 0 (2 * Real.pi) → ∀ x ∈ Metric.ball x₀ δ, ‖F' x θ‖ ≤ B := by
    filter_upwards with θ _ x hx
    have hc_norm : ‖c θ‖ = (d.factorial : ℝ) / (2 * Real.pi) * ρ⁻¹ ^ d := by
      have hcirc : ‖circleMap 0 ρ θ‖ = ρ := by
        rw [norm_circleMap_zero, abs_of_pos hρ]
      simp only [c, coeff, norm_mul, norm_div, norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
        norm_pow, one_div, norm_inv, hcirc, inv_pow]
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hρ0 : ρ ≠ 0 := hρ.ne'
      field_simp [Real.pi_ne_zero, hρ0]
      ring
    have hfderiv_norm : ‖fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x‖ ≤ M / δ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      by_cases hu : u = 0
      · simp [hu]
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      set Ru : ℝ := δ / ‖u‖
      have hRu : 0 < Ru := div_pos hδ hu_pos
      let φ : ℂ → ℂ := fun t => g (x + t • u, circleMap 0 ρ θ)
      have hφ_cb : ∀ t ∈ Metric.closedBall (0 : ℂ) Ru,
          (x + t • u, circleMap 0 ρ θ) ∈ K := by
        intro t ht
        refine ⟨?_, circleMap_mem_closedBall 0 hρ.le θ⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at ht ⊢
        rw [sub_zero] at ht
        have hx_dist : ‖x - x₀‖ < δ := by simpa [dist_eq_norm] using hx
        calc ‖(x + t • u) - x₀‖
            = ‖(x - x₀) + t • u‖ := by abel_nf
          _ ≤ ‖x - x₀‖ + ‖t • u‖ := norm_add_le _ _
          _ = ‖x - x₀‖ + ‖t‖ * ‖u‖ := by rw [norm_smul]
          _ ≤ δ + Ru * ‖u‖ := by gcongr
          _ = 2 * δ := by
              dsimp only [Ru]
              rw [div_mul_cancel₀ _ hu_pos.ne']
              ring
      have hφ_diff : DiffContOnCl ℂ φ (Metric.ball 0 Ru) := by
        have hdiff_cb : DifferentiableOn ℂ φ (Metric.closedBall 0 Ru) := by
          refine hg.comp ?_ (fun t ht => hKU (hφ_cb t ht))
          exact ((differentiableOn_const x).add (differentiableOn_id.smul_const u)).prodMk
            (differentiableOn_const _)
        exact ⟨hdiff_cb.mono Metric.ball_subset_closedBall,
          hdiff_cb.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
      have hφ_bound : ∀ t ∈ Metric.sphere (0 : ℂ) Ru, ‖φ t‖ ≤ M := by
        intro t ht
        exact hM _ (hφ_cb t (Metric.sphere_subset_closedBall ht))
      have hderiv_le : ‖deriv φ 0‖ ≤ M / Ru :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hRu hφ_diff hφ_bound
      have hderiv_eq : deriv φ 0 =
          (fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x) u := by
        have hgx_mem : x ∈ U :=
          hcbU (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx))
        have hgd : DifferentiableAt ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x := by
          refine (hg.differentiableAt (hU.prod Metric.isOpen_ball |>.mem_nhds
            ⟨hgx_mem, hcbBall (circleMap_mem_closedBall 0 hρ.le θ)⟩)).comp x ?_
          exact differentiableAt_id.prodMk (differentiableAt_const _)
        have hid : HasDerivAt (fun t : ℂ => x + t • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add x
        have hgd0 : HasFDerivAt (fun x' : E => g (x', circleMap 0 ρ θ))
            (fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x) (x + (0 : ℂ) • u) := by
          simpa using hgd.hasFDerivAt
        have hcomp : HasDerivAt φ ((fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x) u) 0 := by
          simpa [φ, Function.comp_def] using hgd0.comp_hasDerivAt 0 hid
        exact hcomp.deriv
      rw [hderiv_eq] at hderiv_le
      calc ‖(fderiv ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x) u‖
          ≤ M / Ru := hderiv_le
        _ = (M / δ) * ‖u‖ := by
            dsimp only [Ru]
            rw [div_div_eq_mul_div]
            ring
    dsimp only [F']
    rw [norm_smul, hc_norm]
    exact mul_le_mul_of_nonneg_left hfderiv_norm (by positivity)
  have hFderiv : ∀ᵐ (θ : ℝ) ∂MeasureTheory.volume,
      θ ∈ Set.uIoc 0 (2 * Real.pi) →
        ∀ x ∈ Metric.ball x₀ δ, HasFDerivAt (fun x' => F x' θ) (F' x θ) x := by
    filter_upwards with θ _ x hx
    have hgx_mem : x ∈ U :=
      hcbU (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx))
    have hgd : DifferentiableAt ℂ (fun x' : E => g (x', circleMap 0 ρ θ)) x := by
      refine (hg.differentiableAt (hU.prod Metric.isOpen_ball |>.mem_nhds
        ⟨hgx_mem, hcbBall (circleMap_mem_closedBall 0 hρ.le θ)⟩)).comp x ?_
      exact differentiableAt_id.prodMk (differentiableAt_const _)
    exact hgd.hasFDerivAt.const_smul (c θ)
  have hmain := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hδ) hF_meas)
    hF_int hF'_meas hbound intervalIntegrable_const hFderiv
  have hdiff_int : DifferentiableAt ℂ (fun x => ∫ θ in (0 : ℝ)..(2 * Real.pi), F x θ) x₀ :=
    hmain.differentiableAt
  have hev : (fun x : E => iteratedDeriv d (fun z : ℂ => g (x, z)) 0) =ᶠ[nhds x₀]
      (fun x => ∫ θ in (0 : ℝ)..(2 * Real.pi), F x θ) := by
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
    exact heq_on x hx
  exact (hdiff_int.congr_of_eventuallyEq hev).differentiableWithinAt

private lemma differentiableOn_taylorCoeff :
    ∀ (m : ℕ) (r R : ℝ), 0 < r → 0 < R →
      ∀ f : (Fin m → ℂ) × ℂ → ℂ,
        DifferentiableOn ℂ f (polydisc m r R) →
        ∀ k : Fin m → ℕ,
          DifferentiableOn ℂ (taylorCoeff m k f) (Metric.ball (0 : ℂ) R)
  | 0, r, R, _, _, f, hf, _ => by
      have hmap : Set.MapsTo (fun w : ℂ => (Fin.elim0, w)) (Metric.ball (0 : ℂ) R)
          (polydisc 0 r R) := by
        intro w hw
        refine ⟨fun j => Fin.elim0 j, ?_⟩
        simpa [Metric.mem_ball, dist_zero_right] using hw
      refine hf.comp ?_ hmap
      exact (differentiableOn_const _).prodMk differentiableOn_id
  | m + 1, r, R, hr, hR, f, hf, k => by
      let g : ((Fin m → ℂ) × ℂ) × ℂ → ℂ :=
        fun p => f (Fin.cons (α := fun _ => ℂ) p.2 p.1.1, p.1.2)
      have hg_diff : DifferentiableOn ℂ g (polydisc m r R ×ˢ Metric.ball (0 : ℂ) r) := by
        have hmap : Set.MapsTo
            (fun p : ((Fin m → ℂ) × ℂ) × ℂ => (Fin.cons (α := fun _ => ℂ) p.2 p.1.1, p.1.2))
            (polydisc m r R ×ˢ Metric.ball (0 : ℂ) r) (polydisc (m + 1) r R) := by
          intro ⟨⟨z', w⟩, z₀⟩ ⟨⟨hz', hw⟩, hz₀⟩
          refine ⟨fun j => ?_, hw⟩
          refine Fin.cases ?_ (fun j' => ?_) j
          · simpa [Metric.mem_ball, dist_zero_right] using hz₀
          · simpa using hz' j'
        let L : ((Fin m → ℂ) × ℂ) × ℂ →ₗ[ℂ] (Fin (m + 1) → ℂ) × ℂ :=
          { toFun := fun p => (Fin.cons (α := fun _ => ℂ) p.2 p.1.1, p.1.2)
            map_add' := fun p q => by
              ext i
              · refine Fin.cases ?_ (fun j => ?_) i <;> simp
              · simp
            map_smul' := fun c p => by
              ext i
              · refine Fin.cases ?_ (fun j => ?_) i <;> simp
              · simp }
        have hlin : Differentiable ℂ (fun p : ((Fin m → ℂ) × ℂ) × ℂ =>
            (Fin.cons (α := fun _ => ℂ) p.2 p.1.1, p.1.2)) :=
          L.toContinuousLinearMap.differentiable
        exact hf.comp hlin.differentiableOn hmap
      have hiter : DifferentiableOn ℂ
          (fun p : (Fin m → ℂ) × ℂ =>
            ((k 0).factorial : ℂ)⁻¹ *
              iteratedDeriv (k 0) (fun z₀ : ℂ => f (Fin.cons z₀ p.1, p.2)) 0)
          (polydisc m r R) := by
        refine DifferentiableOn.const_mul ?_ _
        exact differentiableOn_iteratedDeriv (isOpen_polydisc m r R) hr hg_diff (k 0)
      exact differentiableOn_taylorCoeff m r R hr hR _ hiter (Fin.tail k)

end OMA.P_mo_334008

open OMA.S_mo_334008 OMA.P_mo_334008 in
theorem OMA.solution : type_of% @OMA.S_mo_334008.main := by
  intro m r R hr hR f hf k
  have hdiff := differentiableOn_taylorCoeff m r R hr hR f hf k
  exact ⟨hdiff, hdiff.analyticOnNhd Metric.isOpen_ball⟩
