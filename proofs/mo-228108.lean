import OMAStatements.S_mo_228108

namespace OMA.P_mo_228108

open MeasureTheory Metric Set Topology Filter
open scoped Laplacian ENNReal

open OMA.S_mo_228108

/-- Orthogonal linear isometries preserve the open unit ball. -/
private lemma preimage_unitBall {N : ℕ} (O : RN N ≃ₗᵢ[ℝ] RN N) :
    O ⁻¹' unitBall N = unitBall N := by
  ext x
  simp [unitBall, Metric.mem_ball, dist_zero_right]

/-- Orthogonal linear isometries preserve Lebesgue measure restricted to the unit ball. -/
private lemma measurePreserving_unitBall {N : ℕ} (O : RN N ≃ₗᵢ[ℝ] RN N) :
    MeasurePreserving O (volume.restrict (unitBall N)) (volume.restrict (unitBall N)) := by
  have h := O.measurePreserving.restrict_preimage_emb O.toHomeomorph.measurableEmbedding (unitBall N)
  rwa [preimage_unitBall] at h

/-- Change of variables under an orthogonal linear isometry on `unitBall N`. -/
private lemma setIntegral_comp_linearIsometryEquiv {N : ℕ} (O : RN N ≃ₗᵢ[ℝ] RN N)
    (f : RN N → ℝ) :
    ∫ x in unitBall N, f (O x) = ∫ x in unitBall N, f x := by
  have h := O.measurePreserving.setIntegral_preimage_emb
    O.toHomeomorph.measurableEmbedding f (unitBall N)
  rwa [preimage_unitBall] at h

/-- The Laplacian commutes with every orthogonal linear isometry `O : ℝ^N ≃ₗᵢ[ℝ] ℝ^N`. -/
private lemma laplacian_comp_linearIsometryEquiv {N : ℕ} (O : RN N ≃ₗᵢ[ℝ] RN N)
    (f : RN N → ℝ) (x : RN N) :
    Δ (f ∘ O) x = Δ f (O x) := by
  let b := stdOrthonormalBasis ℝ (RN N)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ O) b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map O)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := O.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (Set.mem_univ (O x)) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
  have h' := congrFun (congrArg DFunLike.coe h) ![b i, b i]
  have hvec : (fun k : Fin 2 => O (![b i, b i] k)) = ![O (b i), O (b i)] := by
    ext k; fin_cases k <;> rfl
  simpa [OrthonormalBasis.map_apply, hvec] using h'

/-- The Laplacian of a radial function is radial. -/
private lemma isRadial_laplacian {N : ℕ} {u : RN N → ℝ} (hu : IsRadial u) :
    IsRadial (Δ u) := by
  intro O x
  rw [← laplacian_comp_linearIsometryEquiv O u x]
  have heq : u ∘ O = u := funext (hu O)
  rw [heq]

/-- The Laplacian of a smooth function is continuous. -/
private lemma continuous_laplacian {N : ℕ} {u : RN N → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Continuous (Δ u) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuous_finsetSum _ fun i _ => ?_
  have h2 : ContDiff ℝ (2 : ℕ∞) u := hu.of_le (by norm_cast)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => RN N) ℝ
    ![(stdOrthonormalBasis ℝ (RN N)) i, (stdOrthonormalBasis ℝ (RN N)) i]).continuous.comp
    (h2.continuous_iteratedFDeriv le_rfl)

/-- Every continuous function on `ℝ^N` is integrable on `unitBall N`. -/
private lemma integrableOn_unitBall_of_continuous {N : ℕ} {f : RN N → ℝ} (hf : Continuous f) :
    IntegrableOn f (unitBall N) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : RN N) 1)).mono_set
    Metric.ball_subset_closedBall

/-- Every continuous function on `ℝ^N` belongs to `L²(unitBall N)`. -/
private lemma memLp_unitBall_of_continuous {N : ℕ} {f : RN N → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (unitBall N)) := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (unitBall N)) :=
    hf.aestronglyMeasurable
  have hbdd : ∃ C : ℝ, ∀ x ∈ closedBall (0 : RN N) 1, ‖f x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : RN N) 1).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨C, hC⟩
  obtain ⟨C, hC⟩ := hbdd
  have : IsFiniteMeasure (volume.restrict (unitBall N)) := by
    refine ⟨?_⟩
    simp only [Measure.restrict_apply_univ]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : RN N) 1).measure_lt_top
  refine MemLp.of_bound hmeas C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

/-- `L²` norm on `unitBall N` equals `Real.sqrt (∫ x in unitBall N, |h x|^2)` for `h ∈ L²(Ω)`. -/
private lemma eLpNorm_toReal_eq_sqrt_integral {N : ℕ} {h : RN N → ℝ}
    (hh : MemLp h 2 (volume.restrict (unitBall N))) :
    (eLpNorm h 2 (volume.restrict (unitBall N))).toReal =
      Real.sqrt (∫ x in unitBall N, |h x| ^ 2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
  have htwo : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  rw [htwo, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  congr 1
  have hnn : 0 ≤ᵐ[volume.restrict (unitBall N)] fun x => |h x| ^ 2 :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hint : Integrable (fun x => |h x| ^ 2) (volume.restrict (unitBall N)) := by
    simpa [Real.norm_eq_abs] using hh.integrable_norm_pow (by norm_num)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ENNReal.ofReal_pow (abs_nonneg _)]

/-- Part 1: Every `L²(Ω)`-limit of `{Δ u | u ∈ C_{0,rad}^∞(Ω)}` is radially symmetric a.e. -/
private lemma radial_of_mem_closure {N : ℕ} (g : RN N → ℝ)
    (hg : MemLp g 2 (volume.restrict (unitBall N)))
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ u : RN N → ℝ, IsC0InfRad u ∧
        Real.sqrt (∫ x in unitBall N, |Δ u x - g x| ^ 2) < ε)
    (O : RN N ≃ₗᵢ[ℝ] RN N) :
    (fun x => g (O x)) =ᵐ[volume.restrict (unitBall N)] g := by
  let μΩ : Measure (RN N) := volume.restrict (unitBall N)
  have hmp : MeasurePreserving O μΩ μΩ := measurePreserving_unitBall O
  have hgO : MemLp (g ∘ O) 2 μΩ :=
    hg.comp_measurePreserving hmp
  have hdiff_zero : (eLpNorm (fun x => g (O x) - g x) 2 μΩ).toReal = 0 := by
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨u, hu, hlt⟩ := happrox (ε / 2) (half_pos hε)
    have hΔu_mem : MemLp (Δ u) 2 μΩ :=
      memLp_unitBall_of_continuous (continuous_laplacian hu.1.1)
    have hsub1 : MemLp (fun x => Δ u x - g x) 2 μΩ := hΔu_mem.sub hg
    have hsub2 : MemLp (fun x => g (O x) - Δ u x) 2 μΩ := hgO.sub hΔu_mem
    have hrad : ∀ x, Δ u (O x) = Δ u x := isRadial_laplacian hu.2 O
    have heq_comp : eLpNorm (fun x => g (O x) - Δ u x) 2 μΩ =
        eLpNorm (fun x => Δ u x - g x) 2 μΩ := by
      have h1 : (fun x => g (O x) - Δ u x) = (g - Δ u) ∘ O := by
        ext x; simp [hrad x]
      rw [h1, eLpNorm_comp_measurePreserving (hg.sub hΔu_mem).aestronglyMeasurable hmp]
      refine eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [norm_sub_rev]
    have htri : eLpNorm (fun x => g (O x) - g x) 2 μΩ ≤
        eLpNorm (fun x => g (O x) - Δ u x) 2 μΩ + eLpNorm (fun x => Δ u x - g x) 2 μΩ := by
      have hsplit : (fun x => g (O x) - g x) =
          (fun x => g (O x) - Δ u x) + (fun x => Δ u x - g x) := by
        ext x; simp
      rw [hsplit]
      exact eLpNorm_add_le hsub2.aestronglyMeasurable hsub1.aestronglyMeasurable (by norm_num)
    rw [heq_comp] at htri
    have htop : eLpNorm (fun x => Δ u x - g x) 2 μΩ + eLpNorm (fun x => Δ u x - g x) 2 μΩ ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hsub1.eLpNorm_ne_top, hsub1.eLpNorm_ne_top⟩
    calc
      (eLpNorm (fun x => g (O x) - g x) 2 μΩ).toReal
          ≤ (eLpNorm (fun x => Δ u x - g x) 2 μΩ + eLpNorm (fun x => Δ u x - g x) 2 μΩ).toReal :=
            ENNReal.toReal_mono htop htri
      _ = (eLpNorm (fun x => Δ u x - g x) 2 μΩ).toReal +
            (eLpNorm (fun x => Δ u x - g x) 2 μΩ).toReal :=
            ENNReal.toReal_add hsub1.eLpNorm_ne_top hsub1.eLpNorm_ne_top
      _ = Real.sqrt (∫ x in unitBall N, |Δ u x - g x| ^ 2) +
            Real.sqrt (∫ x in unitBall N, |Δ u x - g x| ^ 2) := by
            rw [eLpNorm_toReal_eq_sqrt_integral hsub1]
      _ ≤ ε / 2 + ε / 2 := add_le_add hlt.le hlt.le
      _ = ε := add_halves ε
  have hsub_mem : MemLp (fun x => g (O x) - g x) 2 μΩ := hgO.sub hg
  have heLp0 : eLpNorm (fun x => g (O x) - g x) 2 μΩ = 0 := by
    have h := (ENNReal.toReal_eq_zero_iff _).1 hdiff_zero
    exact h.resolve_right hsub_mem.eLpNorm_ne_top
  have hae0 := (eLpNorm_eq_zero_iff hsub_mem.aestronglyMeasurable (by norm_num)).1 heLp0
  filter_upwards [hae0] with x hx
  exact sub_eq_zero.1 hx

/-- Coordinate reflection negating coordinate `i₀` in `ℝ^N`. -/
private noncomputable def coordReflect {N : ℕ} (i₀ : Fin N) : RN N ≃ₗᵢ[ℝ] RN N :=
  { toLinearEquiv :=
      { toFun := fun x => WithLp.toLp 2 (fun i => if i = i₀ then -x i else x i)
        invFun := fun x => WithLp.toLp 2 (fun i => if i = i₀ then -x i else x i)
        map_add' := fun x y => by
          ext i; by_cases h : i = i₀ <;> simp [h]; ring
        map_smul' := fun c x => by
          ext i; by_cases h : i = i₀ <;> simp [h]
        left_inv := fun x => by
          ext i; by_cases h : i = i₀ <;> simp [h]
        right_inv := fun x => by
          ext i; by_cases h : i = i₀ <;> simp [h] }
    norm_map' := fun x => by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i = i₀ <;> simp [h] }

private lemma coordReflect_apply {N : ℕ} (i₀ : Fin N) (x : RN N) (i : Fin N) :
    coordReflect i₀ x i = if i = i₀ then -x i else x i := rfl

/-- Laplacian of the cubic coordinate function `x ↦ (x i₀)^3` equals `6 * x i₀`. -/
private lemma laplacian_coord_cube {N : ℕ} (i₀ : Fin N) (x : RN N) :
    Δ (fun y : RN N => (y i₀) ^ 3) x = 6 * x i₀ := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  let p : RN N →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hcomp : (fun y : RN N => (y i₀) ^ 3) = (fun t : ℝ => t ^ 3) ∘ p := rfl
  have hsmooth : ContDiff ℝ (2 : ℕ∞) (fun t : ℝ => t ^ 3) := contDiff_id.pow 3
  rw [hcomp]
  have hderiv := p.iteratedFDeriv_comp_right hsmooth x (i := 2) le_rfl
  simp_rw [hderiv, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hterm : ∀ j : Fin N,
      iteratedFDeriv ℝ 2 (fun t : ℝ => t ^ 3) (p x) (fun k : Fin 2 => p (![b j, b j] k)) =
        if j = i₀ then 6 * x i₀ else 0 := by
    intro j
    by_cases hj : j = i₀
    · subst hj
      rw [if_pos rfl]
      have hvec : (fun k : Fin 2 => p (![b j, b j] k)) = fun _ : Fin 2 => (1 : ℝ) := by
        ext k; fin_cases k <;> simp [p, b, EuclideanSpace.basisFun_apply]
      rw [hvec, ← iteratedDeriv_eq_iteratedFDeriv]
      have hd1 : deriv (fun t : ℝ => t ^ 3) = fun t : ℝ => 3 * t ^ 2 := by
        ext t; simp [(hasDerivAt_pow 3 t).deriv]
      have hd2 : deriv (fun t : ℝ => 3 * t ^ 2) = fun t : ℝ => 6 * t := by
        ext t
        rw [((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).deriv]
        ring
      simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd1, hd2]
      rfl
    · rw [if_neg hj]
      have hvec : (fun k : Fin 2 => p (![b j, b j] k)) = fun _ : Fin 2 => (0 : ℝ) := by
        ext k; fin_cases k <;> simp [p, b, EuclideanSpace.basisFun_apply, Ne.symm hj]
      rw [hvec]
      exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) rfl
  simp_rw [hterm]
  simp

/-- A nonnegative continuous function on `ℝ^N` that is strictly positive at a point of `unitBall N`
has strictly positive integral over `unitBall N`. -/
private lemma setIntegral_pos_of_continuous_nonneg {N : ℕ} {h : RN N → ℝ}
    (hcont : Continuous h) (hnn : ∀ x, 0 ≤ h x) {x₀ : RN N}
    (hx₀ : x₀ ∈ unitBall N) (hpos : 0 < h x₀) :
    0 < ∫ x in unitBall N, h x := by
  have hopen1 : IsOpen (unitBall N) := Metric.isOpen_ball
  have hopen2 : IsOpen {x : RN N | h x₀ / 2 < h x} := isOpen_lt continuous_const hcont
  have hx₀_mem : x₀ ∈ unitBall N ∩ {x : RN N | h x₀ / 2 < h x} := ⟨hx₀, half_lt_self hpos⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.1 (hopen1.inter hopen2) x₀ hx₀_mem
  have hball_sub : Metric.ball x₀ δ ⊆ unitBall N := hδ_sub.trans Set.inter_subset_left
  have hball_val : ∀ x ∈ Metric.ball x₀ δ, h x₀ / 2 ≤ h x := fun x hx =>
    (hδ_sub hx).2.le
  have hvol_pos : 0 < (volume (Metric.ball x₀ δ)).toReal := by
    refine ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hδ_pos).ne' ?_
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall x₀ δ).measure_lt_top |>.ne
  have hint_ball : IntegrableOn h (Metric.ball x₀ δ) volume :=
    (integrableOn_unitBall_of_continuous hcont).mono_set hball_sub
  have hint_const : IntegrableOn (fun _ : RN N => h x₀ / 2) (Metric.ball x₀ δ) volume :=
    integrableOn_unitBall_of_continuous continuous_const |>.mono_set hball_sub
  have h1 : (volume (Metric.ball x₀ δ)).toReal * (h x₀ / 2) ≤ ∫ x in Metric.ball x₀ δ, h x := by
    have hle : ∫ x in Metric.ball x₀ δ, (h x₀ / 2) ≤ ∫ x in Metric.ball x₀ δ, h x :=
      setIntegral_mono_on hint_const hint_ball measurableSet_ball hball_val
    simpa [MeasureTheory.setIntegral_const, Measure.real, smul_eq_mul] using hle
  have h2 : ∫ x in Metric.ball x₀ δ, h x ≤ ∫ x in unitBall N, h x :=
    setIntegral_mono_set (integrableOn_unitBall_of_continuous hcont)
      (Filter.Eventually.of_forall hnn) (Filter.Eventually.of_forall hball_sub)
  exact lt_of_lt_of_le (mul_pos hvol_pos (half_pos hpos)) (h1.trans h2)

/-- Part 2: Construct an odd smooth compactly supported test function `v ∈ C_0^∞(Ω)` with
strictly positive `‖Δ v‖_{L²(Ω)}`, orthogonal to `Δ u` for every `u ∈ C_{0,rad}^∞(Ω)`. -/
private lemma exists_nonradial_separated {N : ℕ} (hN : 0 < N) :
    ∃ (v : RN N → ℝ) (c : ℝ),
      IsC0Inf v ∧ 0 < c ∧
      ∀ u : RN N → ℝ, IsC0InfRad u → c ≤ laplacianNorm (u - v) := by
  let i₀ : Fin N := ⟨0, hN⟩
  let R : RN N ≃ₗᵢ[ℝ] RN N := coordReflect i₀
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 4, by norm_num, by norm_num⟩
  let φ : RN N → ℝ := fun x => b (‖x‖ ^ 2)
  let v : RN N → ℝ := fun x => (x i₀) ^ 3 * φ x
  -- Smoothness of `v`.
  have hnorm_sq_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : RN N => ‖x‖ ^ 2) := by
    have h : (fun x : RN N => ‖x‖ ^ 2) = fun x => inner ℝ x x := by
      ext x; rw [real_inner_self_eq_norm_sq]
    rw [h]
    exact contDiff_id.inner ℝ contDiff_id
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := b.contDiff.comp hnorm_sq_smooth
  have hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v :=
    (((EuclideanSpace.proj i₀ : RN N →L[ℝ] ℝ).contDiff).pow 3).mul hφ_smooth
  -- Compact support inside `unitBall N`.
  have hv_supp : tsupport v ⊆ unitBall N := by
    have hsub : Function.support v ⊆ closedBall (0 : RN N) (1 / 2) := by
      intro x hx
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hdist : b.rOut ≤ dist (‖x‖ ^ 2) (0 : ℝ) := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
        dsimp only [b]
        nlinarith
      have hb0 : φ x = 0 := b.zero_of_le_dist hdist
      exact hx (by simp [v, hb0])
    exact (closure_minimal hsub isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by norm_num))
  have hv_c0 : IsC0Inf v := ⟨hv_smooth, hv_supp⟩
  -- Oddness of `v` and `Δ v` under `R`.
  have hv_odd : ∀ x : RN N, v (R x) = -v x := fun x => by
    have hnorm : ‖R x‖ = ‖x‖ := R.norm_map x
    have hcoord : R x i₀ = -x i₀ := by simp [R, coordReflect_apply]
    simp only [v, φ, hnorm, hcoord]
    ring
  have hΔv_odd : ∀ x : RN N, Δ v (R x) = -Δ v x := fun x => by
    rw [← laplacian_comp_linearIsometryEquiv R v x]
    have heq : v ∘ R = -v := funext hv_odd
    rw [heq, InnerProductSpace.laplacian_neg]
    rfl
  -- Strict positivity of `∫_Ω |Δ v|^2`.
  let x₀ : RN N := (1 / 8 : ℝ) • EuclideanSpace.single i₀ (1 : ℝ)
  have hx₀_ball : x₀ ∈ Metric.ball (0 : RN N) (1 / 4) := by
    rw [Metric.mem_ball, dist_zero_right]
    simp only [x₀, norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one,
      mul_one]
    norm_num
  have hΔv_x₀ : Δ v x₀ = 3 / 4 := by
    have hev : v =ᶠ[𝓝 x₀] fun y : RN N => (y i₀) ^ 3 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hmem : ‖y‖ ^ 2 ∈ closedBall (0 : ℝ) b.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
        dsimp only [b]
        nlinarith [norm_nonneg y]
      have h1 : φ y = 1 := b.one_of_mem_closedBall hmem
      simp [v, h1]
    have hcongr := (InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds
    rw [hcongr, laplacian_coord_cube]
    simp [x₀]
    norm_num
  have hΔv_cont : Continuous (Δ v) := continuous_laplacian hv_smooth
  have hint_v_pos : 0 < ∫ x in unitBall N, |Δ v x| ^ 2 := by
    refine setIntegral_pos_of_continuous_nonneg (hΔv_cont.abs.pow 2) (fun _ => sq_nonneg _)
      (Metric.ball_subset_ball (by norm_num) hx₀_ball) ?_
    rw [hΔv_x₀]
    norm_num
  -- Take `c = laplacianNorm v > 0`.
  refine ⟨v, laplacianNorm v, hv_c0, Real.sqrt_pos.2 hint_v_pos, ?_⟩
  intro u hu
  have hΔu_cont : Continuous (Δ u) := continuous_laplacian hu.1.1
  have hΔu_even : ∀ x : RN N, Δ u (R x) = Δ u x := isRadial_laplacian hu.2 R
  have horth : ∫ x in unitBall N, Δ u x * Δ v x = 0 := by
    have hchg := setIntegral_comp_linearIsometryEquiv R (fun x => Δ u x * Δ v x)
    have hneg : (fun x => Δ u (R x) * Δ v (R x)) = fun x => -(Δ u x * Δ v x) := by
      ext x; rw [hΔu_even x, hΔv_odd x]; ring
    rw [hneg, integral_neg] at hchg
    linarith
  have hΔsub : ∀ x : RN N, Δ (u - v) x = Δ u x - Δ v x := fun x =>
    (hu.1.1.of_le (by norm_cast)).contDiffAt.laplacian_sub
      (hv_smooth.of_le (by norm_cast)).contDiffAt
  have hpyth : ∫ x in unitBall N, |Δ (u - v) x| ^ 2 =
      (∫ x in unitBall N, |Δ u x| ^ 2) + (∫ x in unitBall N, |Δ v x| ^ 2) := by
    have hexp : ∀ x : RN N, |Δ (u - v) x| ^ 2 =
        |Δ u x| ^ 2 + |Δ v x| ^ 2 - 2 * (Δ u x * Δ v x) := fun x => by
      rw [hΔsub x, sq_abs, sq_abs, sq_abs]
      ring
    simp_rw [hexp]
    have h1 : IntegrableOn (fun x => |Δ u x| ^ 2) (unitBall N) volume :=
      integrableOn_unitBall_of_continuous (hΔu_cont.abs.pow 2)
    have h2 : IntegrableOn (fun x => |Δ v x| ^ 2) (unitBall N) volume :=
      integrableOn_unitBall_of_continuous (hΔv_cont.abs.pow 2)
    have h3 : IntegrableOn (fun x => 2 * (Δ u x * Δ v x)) (unitBall N) volume :=
      integrableOn_unitBall_of_continuous (continuous_const.mul (hΔu_cont.mul hΔv_cont))
    have h12 : IntegrableOn (fun x => |Δ u x| ^ 2 + |Δ v x| ^ 2) (unitBall N) volume := h1.add h2
    rw [integral_sub h12 h3, integral_add h1 h2, integral_const_mul, horth]
    ring
  unfold laplacianNorm
  apply Real.sqrt_le_sqrt
  rw [hpyth]
  have hu_nn : 0 ≤ ∫ x in unitBall N, |Δ u x| ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  linarith

end OMA.P_mo_228108

open OMA.S_mo_228108 OMA.P_mo_228108

theorem OMA.solution : type_of% @OMA.S_mo_228108.main := by
  intro N hN
  exact ⟨fun g hg happrox O => radial_of_mem_closure g hg happrox O,
    exists_nonradial_separated hN⟩
